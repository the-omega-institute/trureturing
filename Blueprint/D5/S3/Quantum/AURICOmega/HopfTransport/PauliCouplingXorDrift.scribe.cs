using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingXorDriftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For distinct points on one Bell-output line, the unique joint tables are farther apart than their XOR laws.",
        H("A sharp comparison of joint-table and XOR distances"),
        Blocks(
            Describe.Lean(DescribeId.Create("xor-lift-drift"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingXorDrift.xor_lift_drift_spec"),
                H("Unique lifts with unequal distances"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Both marginals are uniform on the labels 0, X and Y. "
                    + "For s and t in [0, 1], use the XOR output line "
                    + "q(t) = (1, 2t, 0, 2(1−t))/3 in the label order 0, X, Y, Z. "
                    + "The supported off-diagonal entries lie on the path 0, X, Y. "
                    + "The row and column sums agree, so each edge has equal weights in "
                    + "its two directions. The X and Z output masses fix those weights, "
                    + "and the row sums fix the diagonal. For parameters s and t, the "
                    + "six varying entries each contribute |s−t|/3 to the sum of absolute "
                    + "differences. The two varying output entries each contribute "
                    + "2|s−t|/3. Thus the table total variation is |s−t| and "
                    + "the XOR total variation is 2|s−t|/3."))),
                DescribeRole.Theorem)),
        []));
}
