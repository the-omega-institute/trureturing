"""Compare the issued FLINT provider with the experiment author's own implementation."""
import importlib.util
import json
from pathlib import Path
import sys

library, author, paper = (Path(p).resolve() for p in sys.argv[1:])
module_spec = importlib.util.spec_from_file_location("_trureturing_xi_arb", library)
candidate = importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(candidate)
sys.path.insert(0, str(author))
from xi_quantization import generate_inputs

published = json.loads(paper.read_text().split("```json\n")[1].split("\n```")[0])
for precision, digits in ((128, 18), (128, 40), (128, 100), (193, 57), (256, 40), (1024, 100), (2048, 18)):
    actual = candidate.certify(precision, digits)
    expected = generate_inputs(precision, digits)
    assert actual == expected, (precision, digits, actual, expected)
    if (precision, digits) == (256, 40):
        assert json.loads(json.dumps(actual)) == [published["rational_intervals_a_b_d"], published["input_certification"]]
    print(f"{precision} bits, {digits} digits, certified at {actual[1]['precision_bits']} bits", flush=True)
for precision, digits in ((127, 18), (2049, 18), (128, 17), (128, 101)):
    try:
        candidate.certify(precision, digits)
    except ValueError as error:
        assert str(error) == "unsupported precision/digits"
    else:
        raise AssertionError((precision, digits))
