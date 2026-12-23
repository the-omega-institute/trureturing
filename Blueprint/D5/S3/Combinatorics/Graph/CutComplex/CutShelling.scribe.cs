using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class CutShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/CutShelling";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/chandrakar2025hexagonalgridcuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Cut-complex shellability is equivalent to ordered deleted-set exchange.",
            "evidence-not-specified-by-formal-manifest"),
        H("Ordered exchange for cut complexes"),
        Blocks(
            Definition("no-four-cycle", "NoFourCycle", "Absence of four-cycles",
                AssessedProvenance.FromRepo(),
                "Two distinct vertices cannot have two distinct common neighbors. In a simple graph "
                + "this excludes every four-cycle, including a cycle with chords."),
            Definition("disconnected-set", "DisconnectedSet", "Disconnected deleted sets",
                AssessedProvenance.FromLiterature(Source),
                "A deleted set T has k vertices and the induced graph G[T] is disconnected."),
            Definition("cut-faces", "cutFaces", "Faces and facets of the cut complex",
                AssessedProvenance.FromLiterature(Source),
                "In Definition 2.5 a face is any subset of the complement of a disconnected deleted set. "
                + "All these complements have the same cardinality, so they are exactly the facets. "
                + "At k = 4 the facets are the complements of the disconnected induced four-sets. "
                + "A witness with empty complement contributes the empty face. The face family is void "
                + "when the graph has no disconnected deleted set of size k."),
            Definition("has-cut-shelling", "HasCutShelling", "A ridge shelling of all facets",
                AssessedProvenance.FromLiterature(Source),
                "The order enumerates every facet exactly once. Each facet has |V| − k vertices. "
                + "For each earlier facet Fᵢ and later facet Fⱼ there is a facet Fₗ before Fⱼ with "
                + "Fₗ ∩ Fⱼ = Fⱼ ∖ {w} for some w ∈ Fⱼ ∖ Fᵢ. This is the ridge criterion in §2.3.1. "
                + "The void complex is shellable by the order of length zero."),
            Describe.Lean(
                DescribeId.Create("shelling-iff-ordered-deleted-set-exchange"),
                DeclarationHandle.Create(Module + ".hasCutShelling_iff_exists_exchange_order"),
                H("Shellability is equivalent to ordered deleted-set exchange"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The cut complex is shellable exactly when the disconnected deleted "
                        + "sets admit a linear order in which, for each S before T, there is a U before T "
                        + "and a vertex w ∈ S ∖ T such that U ∖ T = {w}.")),
                    Paragraph(Text("Order the facets by their corresponding deleted sets. Complementation "
                        + "is a bijection onto all facets. It gives Uᶜ ∩ Tᶜ = Tᶜ ∖ {w}, with w ∈ Tᶜ ∖ Sᶜ, "
                        + "so this order satisfies the ridge condition.")),
                    Paragraph(Text("Conversely, order deleted sets by the positions of their complements "
                        + "in the facet shelling. The ridge witness gives w ∈ Tᶜ ∖ Sᶜ = S ∖ T, and its "
                        + "ridge identity then gives U ∖ T = {w}. An empty facet order pulls back to "
                        + "the order on the empty deleted-set family."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title,
        AssessedProvenance provenance, string narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(narrative))),
            DescribeRole.Definition);
}
