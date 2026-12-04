import cocotb
import test_blind_cec_checker as T
from cec_model import CecInitiator


@cocotb.test()
async def probe(dut):
    async def body(b):
        await b.send([0xFF], expect_status=0x04, label="probe broadcast poll")
        comp = CecInitiator([0x30], start_on_line_fall=True)
        try:
            await b.send([0xFF], competitor=comp, expect_status=0x01, expect_bus=[0x30], label="probe vs competitor")
        except AssertionError as e:
            msg = str(e)
            dut._log.info("EXPECTED FAILURE:\n" + msg)
            assert "dut.must_stop" in msg and "program reports status 0x04" in msg
        else:
            raise AssertionError("probe should have been flagged")
        b.n_v = len(b.chk.violations)
        await b.send([0xFF], expect_status=0x04, label="probe again")
    await T.run(dut, False, body)
