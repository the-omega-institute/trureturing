using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class PrimeDegreeAtomsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In finite connected regular graphs of prime degree with at most two edge orbits, "
        + "atoms partition the vertices when connectivity is below the degree.",
        H("Atoms in graphs of prime degree"),
        Blocks(
            Describe.Lean(DescribeId.Create("edge-orbit-cover"),
                DeclarationHandle.Create(Prefix + "EdgeOrbitCover"), H("Cover by two edge representatives"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "A pair of unordered edges covers the edge set when each edge is the image "
                    + "of one representative under an automorphism of the whole graph. "
                    + "The two representatives may coincide."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("prime-degree-atom-cover"),
                DeclarationHandle.Create(Prefix + "atom_cover"), H("Atoms cover the vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Let a finite connected simple graph have prime common degree, at most two "
                    + "unordered edge orbits and vertex connectivity below its degree. Every vertex "
                    + "belongs to an atom. Otherwise connectedness gives an edge between the union "
                    + "of the atoms and its complement. There is an internal atom edge because each "
                    + "atom vertex has degree larger than the size of its boundary. The orbit of "
                    + "that internal edge is disjoint from the orbit of the crossing edge. "
                    + "Every edge at an uncovered vertex therefore joins it to an atom. "
                    + "Automorphisms fixing the uncovered vertex make its nonempty neighbor "
                    + "intersections with the atoms equally large. Each has at least two vertices "
                    + "by atom minimality and misses a neighbor on the opposite side of the fragment. "
                    + "Its size would be a proper divisor greater than one of the prime degree. "
                    + "This is the repository's direct proof of atom coverage. In Bašić and "
                    + "Potočnik's Theorem 2 (arXiv:2612.18646v1), the vertex-intransitive case "
                    + "requires connectivity at least the least prime divisor of the degree. "
                    + "At prime degree, connectivity below the degree therefore forces vertex "
                    + "transitivity. An atom exists below the degree, and its automorphic images "
                    + "then cover the vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("atom-boundary-factorization"),
                DeclarationHandle.Create(Prefix + "vertexConnectivity_eq_boundaryAtoms_mul"),
                H("Connectivity factors through the atom boundary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text(
                    "Assume atoms cover the vertices. Each vertex in the boundary of an atom "
                    + "belongs to a unique atom wholly contained in that boundary. "
                    + "All atoms have the same size, so the size of the boundary, which equals "
                    + "the vertex connectivity, is the number of boundary atoms times the atom size. "
                    + "This formalizes the boundary count in the proof of Claim 3(ii), in Case II "
                    + "of Theorem 2. The Lean statement isolates that count for any finite simple "
                    + "graph whose atoms cover its vertices."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("at-least-two-boundary-atoms"),
                DeclarationHandle.Create(Prefix + "one_lt_card_boundaryAtoms"),
                H("A nonempty atom boundary contains at least two atoms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text(
                    "Under the same covering hypothesis, suppose the nonempty boundary of "
                    + "an atom A is a single atom B. The boundary of B contains all of A "
                    + "and a vertex on the opposite side of A, since the two fragment sides "
                    + "have the same boundary. This makes the boundary of B larger than A, "
                    + "although its size is the vertex connectivity and equals the size of B "
                    + "and hence of A. This is the argument for at least two boundary atoms "
                    + "in the proof of Claim 3(ii), stated here for a covered graph with a "
                    + "nonempty atom boundary."))), DescribeRole.Lemma))));
}
