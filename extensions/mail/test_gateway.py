"""Checks of the mail gateway that need no mail server:  python3 -m unittest discover extensions/mail"""

import importlib.util
import pathlib
import unittest

_path = pathlib.Path(__file__).with_name("kleis-mail-gateway.py")
_spec = importlib.util.spec_from_file_location("gateway", _path)
gateway = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gateway)


class Conn:
    """Records the IMAP commands it is sent and answers each with OK."""

    def __init__(self):
        self.sent = []

    def select(self, mailbox, readonly=False):
        self.sent.append(("SELECT", mailbox))
        return "OK", [b"1"]

    def uid(self, *args):
        self.sent.append(args)
        return "OK", [None]


class SetFlags(unittest.TestCase):
    def stores(self, conn):
        return [c for c in conn.sent if c[0] == "STORE"]

    def test_seen_is_set(self):
        conn = Conn()
        gateway.set_flags(conn, "INBOX", 7, {"add": ["\\Seen"]})
        self.assertEqual(self.stores(conn), [("STORE", "7", "+FLAGS.SILENT", "(\\Seen)")])

    def test_deleted_is_refused_in_any_case(self):
        for flag in ("\\Deleted", "\\deleted", "\\DELETED"):
            conn = Conn()
            with self.assertRaises(gateway.Fail):
                gateway.set_flags(conn, "INBOX", 7, {"add": ["\\Seen", flag]})
            self.assertEqual(self.stores(conn), [])

    def test_deleted_may_be_removed(self):
        conn = Conn()
        gateway.set_flags(conn, "INBOX", 7, {"remove": ["\\Deleted"]})
        self.assertEqual(self.stores(conn), [("STORE", "7", "-FLAGS.SILENT", "(\\Deleted)")])


if __name__ == "__main__":
    unittest.main()
