using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicIncidenceBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting two-edge overlaps bounds the number of successful triples.",
        H("Incidence lower bounds"),
        Blocks(
            Entry("eligible_lower_bound", "Eligible-pair incidence bound",
                "Let n be the ambient order, q the eligible-pair count, t the productive-triple count, and x the component contribution at rank three. For n at least nine, (n−9)q + 4t ≤ x. An eligible edge has at least n−4 successful extensions. Productive pairs give an extra 3t incidences in total. The eligible degree is at most six, so the sum of two-edge overlaps is at most 5q. The t productive triangles restore one term each in inclusion–exclusion."),
            Entry("productive_lower_bound", "Productive-pair incidence bound",
                "Let s be the number of pairs contained in productive triples. For n at least five, (n−12)s + 13t ≤ x + (12−n)s with natural subtraction. At a vertex the number r of productive triples is at most three, and its productive degree d satisfies r ≤ d ≤ 2r. The number of two-edge overlaps there is at most 4d−3r, giving a total of at most 8s−9t. Counting the extra 3t incidences and restoring the t productive triangles gives the bound."))));

    private static DocumentBlock Entry(string selector, string title, string body) =>
        Describe.Lean(
            DescribeId.Create(selector.Replace('_', '-')),
            DeclarationHandle.Create(Owner + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))),
            DescribeRole.Theorem);
}
