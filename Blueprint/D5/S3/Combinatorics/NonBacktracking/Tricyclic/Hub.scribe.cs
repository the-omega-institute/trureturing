using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class HubDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The hub core has three loops joined by three distinct spokes. Its length tuple is [a,p,q,r,b,c] in row order, with p,q,r the bridge lengths.",
        H("Sharp hub optimization"),
        Blocks(
            Describe.Lean(DescribeId.Create("hub-polynomial"),
                DeclarationHandle.Create(Prefix + "hub_polynomial"), H("Hub quadratic"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exact table gives a polynomial of the three cycle lengths and the three bridges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hub-optimum"),
                DeclarationHandle.Create(Prefix + "hub_optimum"), H("Unit bridges and balanced cycles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For bridges of positive integer length, the hub bound is attained precisely at unit bridges and balanced cycle lengths."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hub-total"),
                DeclarationHandle.Create(Prefix + "hub_total"), H("Total hub length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The total length is a+b+c+p+q+r."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-optimum"),
                DeclarationHandle.Create(Prefix + "large_optimum"), H("Large-order bound and equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For all rows with lengths at least their base and total m≥12, the hub optimum dominates. Equality forces the hub with unit bridges and balanced cycle lengths."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-witness-spec"),
                DeclarationHandle.Create(Prefix + "largeWitness_spec"), H("A canonical maximizing tuple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every m≥12, the canonical triple with sum m−3 satisfies the base, total and optimum conditions."))), DescribeRole.Theorem))));
}
