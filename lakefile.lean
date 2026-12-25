import Lake
open Lake DSL

package kleis where
  version := v!"0.1.0"
  testDriver := "tests"
  moreLinkArgs := #["-lssl", "-lcrypto"]

-- Pinned to a revision rather than tracking a branch: what this builds against
-- is the thing whose datalog engine and curve arithmetic the properties in
-- DESIGN.md are stated over, and a dependency that moved underneath them would
-- make those statements about something else.
require «lean-biscuit» from git
  "https://github.com/chrisflav/lean-biscuit" @ "a443ec0ef02f5ae2501e65b2f4319367201daaeb"

/-- The OpenSSL headers to compile the shims against: `KLEIS_OPENSSL_INCLUDE` if set, otherwise
the ones `scripts/openssl-headers.sh` installs under `.lake/openssl/include`.  The binaries link
the static OpenSSL inside the Lean toolchain, which ships no headers; that script installs the
headers of the same release, so what `ffi/Tls.c` is compiled against is what it is linked with.
Without either, the compiler's default include path is used, and `ffi/Tls.c` refuses headers
older than OpenSSL 4. -/
private def opensslInclude (pkg : Package) : IO (Option System.FilePath) := do
  if let some dir ← IO.getEnv "KLEIS_OPENSSL_INCLUDE" then
    if !dir.isEmpty then return some dir
  let dir := pkg.dir / ".lake" / "openssl" / "include"
  if ← (dir / "openssl" / "opensslv.h").pathExists then return some dir
  return none

/-- Compile a C shim under `ffi/` into a static library of the same name. -/
private def ffiStaticLib (pkg : Package) (name : String) : FetchM (Job System.FilePath) := do
  let cFile := pkg.dir / "ffi" / s!"{name}.c"
  let mut cSrc ← inputTextFile cFile
  let mut opensslFlags := #[]
  if let some dir ← opensslInclude pkg then
    opensslFlags := #["-I", dir.toString]
    -- Rebuilt when the headers move to another release.
    cSrc := cSrc.add (← inputTextFile (dir / "openssl" / "opensslv.h"))
  let oFile := pkg.buildDir / "ffi" / s!"{name}.o"
  let oJob ← buildFileAfterDep oFile cSrc fun _ => do
    compileO oFile cFile
      (#["-I", (← getLeanIncludeDir).toString] ++ opensslFlags ++ #["-fPIC", "-O2"])
  let libFile := pkg.buildDir / "lib" / nameToStaticLib name
  liftM <| buildFileAfterDep libFile oJob fun oFile => do
    compileStaticLib libFile #[oFile]

/-- TLS over OpenSSL, backing `Kleis.Net.Tls`.  A byte transform over memory
BIOs: it never sees a socket. -/
extern_lib Tls pkg := ffiStaticLib pkg "Tls"

/-- Name resolution, backing `Kleis.Net.Resolve`.  Lean's networking has sockets
but no resolver. -/
extern_lib Net pkg := ffiStaticLib pkg "Net"

@[default_target]
lean_lib Kleis

lean_lib KleisTests where
  globs := #[.andSubmodules `KleisTests]

/-- The client: everything a person types. -/
@[default_target]
lean_exe kleis where
  root := `Main

/-- The daemon: the proxy and the control API, in the one process that holds
credentials. -/
@[default_target]
lean_exe kleisd where
  root := `Kleisd

lean_exe tests where
  root := `KleisTests.Main
