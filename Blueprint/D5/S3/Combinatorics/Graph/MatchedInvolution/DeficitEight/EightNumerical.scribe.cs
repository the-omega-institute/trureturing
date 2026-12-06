using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightNumericalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded copy-index recurrence agrees with the general two-weight convolution. The numerical weight and histogram tables supply checked inputs for the all-order count reduction.",
        H("Eight numerical"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightnumerical-coefficientfast-eq"),
                DeclarationHandle.Create(Prefix + "coefficientFast_eq"),
                H("Coefficient fast eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any list of weights with positive edge costs, limiting the copy index in the coefficient recurrence to the feasible edge range preserves its value."))), DescribeRole.Theorem),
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
