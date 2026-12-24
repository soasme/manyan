"""Every form of the language against its twin in TLA+ text, state for state and step for step."""

from pathlib import Path

import pytest
from cfg import stated_by_cfg, stated_by_model
from test_ports import found, replace

from manyan_pyspec import models

FORMS = Path(__file__).resolve().parent / "forms"
# model: the status TLC gives it. A model's .cfg has its name.
STATUS = {"Values": 0, "Modules": 0, "FairWeak": 13, "FairStrong": 0, "Symmetry": 12, "View": 0}


@pytest.mark.parametrize("name, status", STATUS.items())
def test_form(name, status, tmp_path):
    model = models(FORMS / "models.py")[name]
    assert stated_by_model(model) == stated_by_cfg((FORMS / f"{name}.cfg").read_text())
    for file in FORMS.glob("*.tla"):
        (tmp_path / file.name).write_text(file.read_text())
    (tmp_path / f"{name}.cfg").write_text((FORMS / f"{name}.cfg").read_text())
    port = found("port", FORMS, name)
    module = tmp_path / f"{model['module'].value}.tla"  # ty: ignore[missing-attribute]
    assert port["status"] == status, port["error"]
    assert port == found("original", module, str(tmp_path / f"{name}.cfg"))
