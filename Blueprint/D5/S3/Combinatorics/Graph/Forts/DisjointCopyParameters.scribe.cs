using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class DisjointCopyParametersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fort packing and equal forcing numbers scale with the number of disjoint copies.",
        H("Fort parameters of disjoint copies"),
        Blocks(
            Node("copy-packing-number", "fortPackingNumber_graph", "Exact fort packing number",
                "This is the identical-copy case of Lemma 2.2. For the upper bound the Lean proof shrinks each packed fort to an embedded fort and groups the results by their copy indices. Within each copy the results remain disjoint and nonempty. For the lower bound, lift a maximum seed packing into every copy."),
            Node("copy-integral-forcing", "integral_forcingNumbers_graph", "Exact forcing numbers when the seed values agree",
                "Lemma 2.2 gives both additivity laws. The Lean proof in the equal-forcing case restricts a cover to a feasible fractional cover in each copy. The union of minimum seed transversals also gives a transversal in the union. If the fractional and ordinary seed values agree, these lower and upper bounds squeeze both union values to the common seed value times the number of copies. The result includes an empty index type.")),
        []));

    private static DocumentBlock Node(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
