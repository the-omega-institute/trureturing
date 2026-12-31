using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalPeriodFareyWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalPeriodFareyWitness", H("Exact period-conditioned closed-box Farey scale spectrum"), Blocks(
            Paragraph(Text("Fix the actual minimal-coordinate-face signed period. The exact universal closed-box scale spectrum then consists of its positive multiples with quotient in the adjacent Farey interval grid spectrum at the original determinant cap divided by the period. The relative-face conductor gives sufficiency. A literal exposed-height integer matrix for every arbitrary coprime pair of normalized coin coefficients, with full determinant attaining the nominated cap, gives necessity. Its signed period is proved on the actual minimal coordinate face, not inferred only from eventual nonnegative feasibility.")),
            Describe.Lean(DescribeId.Create("period-farey-matrix-surj"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_matrix_surj"),
                H("Surjective actual exposed-face matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual height-one columns give an integer right preimage for every target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-matrix-exact-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_matrix_exact_cap"),
                H("Exact nominated determinant cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All full minors obey the positive cap, and the auxiliary height-one columns attain it regardless of divisibility by the period."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-real-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_real_witness"),
                H("Strict witness on the two free coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first two actual coordinates are strictly inside their unit intervals in a closed feasible real table."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-height-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_height_zero"),
                H("Exposed height forces zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegativity and the literal height row force the other three coordinates to vanish in every real feasible table."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-free-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_free_iff"),
                H("Exact actual minimal face"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The free-coordinate predicate picks exactly the first two columns, with no inferred or artificial restriction of the box."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-face-base-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_face_base_zero"),
                H("Actual fixed base vanishes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fixed-coordinate values of the minimal face are zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-face-signed-period"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_face_signed_period"),
                H("Exact signed minimal-face period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All signed integer scales of the actual residual face are precisely multiples of the nominated period, using the arbitrary normalized coprime coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("period-farey-witness-scale-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.period_farey_witness_scale_iff"),
                H("Exact normalized coin law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At any multiple of the period the actual scaled closed box admits a bounded nonnegative integral table exactly when the quotient is a nonnegative combination of the two free coin coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-closed-period-farey-spectrum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPeriodFareyWitness.exact_closed_period_farey_spectrum"),
                H("Exact universal Farey spectrum conditioned on period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every positive exact determinant cap and every positive period not exceeding it, the universal positive closed-box scales are precisely the period multiples whose quotients hit all adjacent Farey intervals at the integer quotient determinant cap."))), DescribeRole.Theorem)
        )));
}
