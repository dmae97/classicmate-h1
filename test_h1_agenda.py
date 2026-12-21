import unittest

import h1


class AgendaCertificateTests(unittest.TestCase):
    def test_first_source_clause_wins_when_ready_in_same_wave(self):
        task = h1.problem(
            "infer first A -> C\n"
            "infer later B B -> C\n"
            "fact b B\n"
            "fact a A\n"
            "query C\n"
        )
        self.assertEqual(h1.produce(task)["derive"], [["a"], ["first", 0]])

    def test_earlier_ready_wave_wins_over_source_order(self):
        task = h1.problem(
            "infer source_first B -> C\n"
            "infer earlier_wave A A -> C\n"
            "infer b A -> B\n"
            "fact a A\n"
            "query C\n"
        )
        self.assertEqual(h1.produce(task)["derive"], [["a"], ["earlier_wave", 0, 0]])
