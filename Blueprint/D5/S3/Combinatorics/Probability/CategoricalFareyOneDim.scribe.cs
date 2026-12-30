using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyOneDimDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyOneDim", H("Exact Farey pair grid in every one-dimensional literal stripe"), Blocks(
            Paragraph(Text("The one-dimensional case of Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575) is proved natively at every determinant cap, not by checking finitely many Farey sequences. An irrational point inside the original rational interval gives a finite Stern-Brocot descent: the unimodular bracket denominators grow until their sum exceeds the cap. Integer determinant-one coefficient identities then prevent any bounded-denominator rational from lying strictly inside that terminal bracket. The existing FareyPairScale hypothesis supplies a nonnegative integral coin representation for its coprime endpoint denominators. Actual active Cramer vertex denominators and the signs of the literal stripe rows transport the grid to the original one-dimensional chamber.")),
            Describe.Lean(DescribeId.Create("rational-fraction"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.rationalFraction"),
                H("Exact real rational fraction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Interpret the given integral numerator and natural denominator in the real field; the subsequent interval theorems require a positive denominator."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unimodular-bracket-interior-denominator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.unimodular_bracket_interior_denominator"),
                H("Bounded denominator exclusion in a terminal bracket"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A rational strictly in a determinant-one bracket has two strictly positive integer cone coefficients; its denominator is therefore at least the sum of the endpoint denominators."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-rational-interval-unimodular"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.bounded_rational_interval_unimodular"),
                H("Unimodular subinterval at every order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start at consecutive integers around a strictly interior irrational point. At every nonterminal mediant step at least one positive unit of denominator sum is gained, so a finite induction reaches a determinant-one bracket whose endpoint denominators are bounded but whose sum exceeds the cap. Neither original endpoint can lie in its interior."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-pair-interval-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_pair_interval_grid"),
                H("Every bounded rational interval meets the Farey scale grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the actual coprime pair coin condition to the good bracket. Its determinant-one identity places the resulting integral numerator inside the original interval at the supplied positive scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-one-dim-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyOneDim.farey_one_dim_stripe"),
                H("Actual one-dimensional integral stripe grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Intrinsic generation and strict feasibility give an actual affinely independent pair of vertices. Their actual Cramer denominators obey the same full minor cap, and the signs of each literal row transport a grid numerator between the two vertices to both required scaled integer inequalities."))), DescribeRole.Theorem)
        )));
}
