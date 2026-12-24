using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness;

internal sealed class LayeredOrientedIncidenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence";
    private const string Prefix = Owner + ".";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/dovzhenoklukashenkomikhalevfiliuta2026inducedpaths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner,
            "Induced oriented copies and incident transversals in layered hosts.",
            "external-open-problem-resolution",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.Digraph.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Order.RelIso.Basic")),
        H("Layered oriented incidence"),
        Blocks(
            Definition("graph", "Simple oriented graphs", "OrientedGraph",
                "The carrier is a type V with a Mathlib Digraph adjacency relation and a proof of asymmetry. This excludes loops and opposite arcs. A binary relation has at most one arc for each ordered pair."),
            Definition("copies", "Induced copies", "InducedCopies",
                "A copy is a finite set S of host vertices with a relation isomorphism from the pattern to the adjacency relation restricted to S. Its existence is a proposition. Every qualifying vertex set is counted once, including for cyclic rotations."),
            Definition("degree", "Induced-copy degree", "copyDegree",
                "For a finite host the degree is the natural cardinality of the subtype of induced copies that contain the designated vertex."),
            Definition("pattern", "Consistently directed patterns", "pattern",
                "For n at least three the vertex type is Fin n. The Boolean c selects forward successor arcs for false, and adds the unique last-to-first arc for true."),
            Definition("layer-vertex", "Layer vertices", "Vertex",
                "For each layer i of a finite ordered sequence, its vertices are indexed by Fin (w i). The host carrier is their dependent disjoint union."),
            Definition("transition", "Forward transitions", "Transition",
                "Each consecutive pair of layers has a Boolean adjacency matrix, with arbitrary layer widths."),
            Definition("host", "Layered oriented host", "host",
                "Forward arcs are present exactly at true matrix entries. For the cyclic pattern every last-to-first arc is included. The condition n at least three ensures asymmetry."),
            Definition("transversal", "Valid transversals", "Transversal",
                "A tuple selects one vertex from every layer and satisfies every forward Boolean transition."),
            Definition("incidence", "Incidence equivalence", "incidentEquiv",
                "For either pattern, valid transversals through the designated layer vertex are equivalent to induced-copy vertex sets containing it. A relation isomorphism implies a bijective layer map, and each valid transversal determines one induced set. Restriction of this bijection to the vertex incidence gives the equivalence for arbitrary widths and transitions."))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create("dovzhenok-induced-oriented-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

}
