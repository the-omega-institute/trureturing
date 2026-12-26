using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineTermDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed expression built from composition and full-word XOR preserves equality of multipliers.",
        H("Fixed affine expressions preserve equality of multipliers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scale-congr"),
                DeclarationHandle.Create(Gid + ".scale_congr"),
                H("Equality of input multipliers passes through a fixed expression"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each literal has the same multiplier in both evaluations. At a composition "
                    + "node the multiplier is the coordinatewise product of the two child "
                    + "multipliers. At an XOR node the high half is the XOR of the children's "
                    + "high halves. Induction through these nodes leaves the output multiplier "
                    + "equal in the two evaluations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-reset-identity-selection"),
                DeclarationHandle.Create(Gid + ".no_reset_identity_selection"),
                H("Ordinary words zero and twenty-one cannot select reset and identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Both ordinary inputs have high half zero. Reset to zero has high half zero "
                    + "and the identity word 1344 has high half 21. A fixed expression would "
                    + "therefore have to send equal multipliers to unequal multipliers."))),
                DescribeRole.Theorem))));
}
