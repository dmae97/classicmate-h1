import unittest

import h1


class DecodeLimitsTests(unittest.TestCase):
    def test_input_at_exact_byte_limit_is_accepted(self):
        self.assertEqual(h1.decode("{}" + " " * (h1.LIMIT - 2)), {})

    def test_input_above_byte_limit_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "64 KiB"):
            h1.decode("{}" + " " * (h1.LIMIT - 1))

    def test_limit_counts_utf8_bytes_not_characters(self):
        source = '{"value":"' + "é" * (h1.LIMIT // 2) + '"}'
        self.assertLess(len(source), h1.LIMIT)
        with self.assertRaisesRegex(ValueError, "64 KiB"):
            h1.decode(source)
