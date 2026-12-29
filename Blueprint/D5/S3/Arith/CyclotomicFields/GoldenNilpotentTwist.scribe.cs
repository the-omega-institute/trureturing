using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenNilpotentTwistDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenNilpotentTwist", H("Exact finite nilpotent twist pairing and clipped length arithmetic"), Blocks(
            Describe.Lean(DescribeId.Create("pairing-coordinate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_coordinate"),
                H("Anti-diagonal coordinate extraction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pairing a finite vector with the reverse-coordinate unit vector gives the selected coordinate exactly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pairing-separates"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_separates"),
                H("Anti-diagonal pairing separates vectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector pairing to zero with every finite test vector is itself zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("annihilator-orthogonal"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.annihilator_orthogonal"),
                H("Annihilator and orthogonal ideal equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the stated separating multiplication-balanced pairing, annihilation of an ideal is equivalent to vanishing of all pairings with that ideal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nilpotent-shift"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.nilpotent_shift"),
                H("Exact finite nilpotent shift"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the two elements have respective vanishing powers, their sum has vanishing power at the indicated combined threshold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clipped-scalar"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_scalar"),
                H("Depth-one scalar length"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With positive coefficient precision, ramification degree and finite quotient length, clipping additionally at one gives exactly length one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("jordan-saturation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.jordan_saturation"),
                H("Exact nilpotent rank saturation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At coefficient precision one and quotient length at least the ramification degree, the clipped observation length is the minimum of rank and ramification degree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clipped-balanced-layer"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_balanced_layer"),
                H("Exact clipped balanced filtration layer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The stated clipped finite length has the exact three-case filtration layer formula determined by its quotient and remainder."))), DescribeRole.Theorem))));
}
