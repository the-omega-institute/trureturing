using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPRankFourExposureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPRankFourExposure", H("Rank-four quadratic exposure and irrational zero rays"), Blocks(
            Paragraph(Text("The split form is positive on all pairings between distinct generator groups, while each rational two-plane has one actual irrational zero line. These facts identify every zero of the literal facet cone.")),
            Describe.Lean(DescribeId.Create("group-span"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_span"),
                H("Rational contact-plane span"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each group of two generators is a linear combination of its actual atom and conjugate companion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("group-nn"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_nn"),
                H("Positive semidefinite contact plane"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every group vector has nonnegative quadratic value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("group-zero-line"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_zero_line"),
                H("Exact single irrational contact line"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A zero group vector is proportional to the actual irrational atom."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("group-bil-strict"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_bil_strict"),
                H("Strict cross polarization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive generator coefficients from distinct groups force positive mutual bilinear value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("copositive-on-cone"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.copositive_on_cone"),
                H("Actual quadratic form is cone-copositive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The split form is nonnegative on every vector satisfying the actual facet inequalities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cone-zero-ray"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.cone_zero_ray"),
                H("Complete real zero-ray classification"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every zero of the actual facet cone is zero or proportional to one of the nine listed atoms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-on-atom-zero"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_on_atom_zero"),
                H("Irrational line has no rational nonzero point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first two exact atom coordinates force a rational vector proportional to that atom to vanish."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-zero-on-cone"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_zero_on_cone"),
                H("No rational nonzero exposed cone zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every rational vector in the actual cone with zero quadratic value is zero."))), DescribeRole.Theorem))));
}
