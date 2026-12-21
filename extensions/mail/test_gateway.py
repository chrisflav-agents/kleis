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

    def test_a_flag_ending_in_a_line_break_is_refused(self):
        for flag in ("\\Seen\n", "\\Seen\r\n", "\\Deleted\n", "$Label\n"):
            for key in ("add", "remove"):
                conn = Conn()
                with self.assertRaises(gateway.Fail):
                    gateway.set_flags(conn, "INBOX", 7, {key: [flag]})
                self.assertEqual(self.stores(conn), [])


class Validation(unittest.TestCase):
    def test_patterns_match_the_whole_value(self):
        for pattern, good in (
            (gateway.FLAG, "\\Seen"),
            (gateway.ADDRESS, "a@example.com"),
            (gateway.MESSAGE_ID, "<id@example.com>"),
            (gateway.DIGITS, "42"),
            (gateway.MEDIA_TYPE, "text/plain"),
        ):
            self.assertTrue(pattern.fullmatch(good))
            for suffix in ("\n", "\r\n"):
                self.assertIsNone(pattern.fullmatch(good + suffix))

    def test_an_address_ending_in_a_line_break_is_refused(self):
        for suffix in ("\n", "\r\n"):
            with self.assertRaises(gateway.Fail):
                gateway.address_list({"to": ["a@example.com" + suffix]}, "to")

    def test_a_subject_with_a_line_break_is_refused(self):
        account = {"smtp": "smtp.example.com", "from": "me@example.com"}
        for subject in ("hi\r\nBcc: x@example.com", "hi\nthere", "hi\r"):
            with self.assertRaises(gateway.Fail) as caught:
                gateway.send(account, {"to": ["a@example.com"], "subject": subject, "text": "t"})
            self.assertEqual(caught.exception.status, 400)


if __name__ == "__main__":
    unittest.main()
