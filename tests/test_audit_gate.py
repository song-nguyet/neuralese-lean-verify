import importlib.util
import pathlib
import unittest


SCRIPT = pathlib.Path(__file__).resolve().parents[1] / "scripts" / "audit.py"


class AuditGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location("neuralese_audit", SCRIPT)
        cls.audit = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.audit)

    def test_accepts_standard_axioms(self):
        records = [{"name": "Neuralese.Example.ok", "axioms": ["propext", "Classical.choice", "Quot.sound"]}]
        self.assertEqual(self.audit.check_axioms(records, {"Neuralese.Example.ok"}), [])

    def test_rejects_sorry_transitively(self):
        records = [{"name": "Neuralese.Example.bad", "axioms": ["sorryAx"]}]
        self.assertTrue(self.audit.check_axioms(records, {"Neuralese.Example.bad"}))

    def test_rejects_native_computation_axiom(self):
        records = [{"name": "Neuralese.Example.bad", "axioms": ["Example._native.decide.ax_1_1"]}]
        self.assertTrue(self.audit.check_axioms(records, {"Neuralese.Example.bad"}))

    def test_rejects_custom_axiom(self):
        records = [{"name": "Neuralese.Example.bad", "axioms": ["assumed_correct"]}]
        self.assertTrue(self.audit.check_axioms(records, {"Neuralese.Example.bad"}))

    def test_rejects_missing_theorem(self):
        self.assertTrue(self.audit.check_axioms([], {"Neuralese.Example.missing"}))

    def test_rejects_duplicate_theorem(self):
        item = {"name": "Neuralese.Example.ok", "axioms": []}
        self.assertTrue(self.audit.check_axioms([item, item], {item["name"]}))

    def test_rejects_empty_audit(self):
        self.assertTrue(self.audit.check_axioms([], set()))


if __name__ == "__main__":
    unittest.main()
