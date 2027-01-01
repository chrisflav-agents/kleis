# Changelog

## Unreleased

### Changed

- A request held for approval by a token with an identity (an unattenuated token whose bearer was
  named) is bound to that identity and its grant, not to the token. It stays pending until its own
  expiry (`approvals.ttl`, 24 h by default) while any token of the identity is valid, so rotating
  the token no longer withdraws it. When it is approved after the token that held it was revoked
  or expired, it is decided again as the identity's current token would decide it, under the grant
  as it is then, and the tap still covers exactly the stored method, URL, headers and body. If the
  grant no longer admits it, or no token of the identity is valid any more, it is not sent and is
  marked `failed` (or `withdrawn`) with the reason, which the approval page and the asker's poll
  show. Requests of tokens without an identity are still withdrawn when their token is revoked or
  expires. See `docs/design/approvals.md` §5.
- Issued-token records now keep the token's identity, and `$data/issued/identities/<identity>` lists
  the tokens issued under each identity.
- `approvals.max_pending` also bounds the requests waiting for one identity, across its tokens.
- A token of the same identity sending the same bytes as a pending request gets that request's
  approval back instead of a second one.

### Fixed

- Large held requests no longer stall the approval store. Base64 and JSON encoding and decoding
  take time linear in the body, and a held request's record is rendered before the approval lock
  is taken, so the lock covers only the count of waiting requests and the write.
