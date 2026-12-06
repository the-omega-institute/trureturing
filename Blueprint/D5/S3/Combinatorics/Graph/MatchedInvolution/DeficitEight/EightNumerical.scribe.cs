using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightNumericalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-weight convolution computes exact support counts and their cumulative values through order sixteen.",
        H("Eight numerical"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-coefficientfast-eq"),
                DeclarationHandle.Create(Prefix + "coefficientFast_eq"),
                H("Coefficient fast eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any list of weights with positive edge costs, limiting the copy index in the coefficient recurrence to the feasible edge range preserves its value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-eight-coefficient"),
                DeclarationHandle.Create(Prefix + "eight_coefficient"),
                H("Eight coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each support order from zero through sixteen, the coefficient of edge weight eight equals the explicit histogram. The nonzero entries at orders five through sixteen are 1, 4, 9, 14, 17, 13, 9, 6, 3, 1, 1, 1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-eight-cumulative"),
                DeclarationHandle.Create(Prefix + "eight_cumulative"),
                H("Eight cumulative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every order from zero through sixteen, summing the checked coefficients gives the cumulative count. The values through order four are zero, followed by 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78, 79."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-weights"),
                DeclarationHandle.Create(Prefix + "weights"),
                H("Weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The list of least positive multiplicity weights for the fifty-two usable connected types at deficit eight."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-deficiteightcount"),
                DeclarationHandle.Create(Prefix + "deficitEightCount"),
                H("Deficit eight count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cumulative table through order sixteen, evaluated at the minimum of the requested order and sixteen."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-supporthistogram"),
                DeclarationHandle.Create(Prefix + "supportHistogram"),
                H("Support histogram"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exact support-order table, with zero outside the list."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-coefficientfast"),
                DeclarationHandle.Create(Prefix + "coefficientFast"),
                H("Coefficient fast"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient recurrence with the copy index limited by division of the edge budget by the first edge cost."))), DescribeRole.Definition)),
        []));
}
