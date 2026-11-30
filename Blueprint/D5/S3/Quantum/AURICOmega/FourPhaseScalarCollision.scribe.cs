using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FourPhaseScalarCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact integer separation of four registered phase labels.",
        H("Four Phase Comparison Collisions"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-phase-integer-collision-criterion"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/FourPhaseScalarCollision.distinct_reports_iff"),
                H("Six inequalities characterize pairwise distinct reports"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let m and n be positive integers, and let A and B be arbitrary "
                        + "integers. Clear the common denominator m⁴ + n⁴ of the four "
                        + "relative phase labels. The integer scores are A(m⁴ + n⁴), "
                        + "−A(m⁴ + n⁴), and A(n⁴ − m⁴) ± 2Bm²n².")),
                    Paragraph(Text("All four are distinct exactly when A and B are nonzero, "
                        + "Am² differs from both signs of Bn², and An² differs from both signs "
                        + "of Bm². Subtract each pair of scores, factor its difference, "
                        + "and cancel the nonzero powers of m and n and the common denominator. "
                        + "This proves both implications without a coprimality assumption."))),
                DescribeRole.Theorem)),
        []));
}
