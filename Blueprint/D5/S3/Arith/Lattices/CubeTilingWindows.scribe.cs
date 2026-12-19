using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices;

internal sealed class CubeTilingWindowsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Lattices/CubeTilingWindows.";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/Convexity/grytczukkisielewiczprzeslawski2026cubetilings");
    private static readonly LibraryNoteRef FleetCodes =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kisielewicz2026cubetilings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite labeling criterion describes the unindexed windows of a discrete cube tiling. "
        + "The windows are constant in the shift exactly when the origin set is a lattice coset.",
        H("Local face partitions of discrete cube tilings"),
        Blocks(
            Paragraph(Text("Question 10.1 asks which collections of point partitions occur and how "
                + "the collection changes with the shift. Work in ℤᵈ with K = {0,1}ᵈ, signed words "
                + "y in K − K, and actual faces Fᵧ = K ∩ (K − y). The map y ↦ Fᵧ is injective. "
                + "The block at z+b contains Fᵧ exactly when z+b−y belongs to the origin set T. "
                + "The unindexed collection is the set of these blocks as b runs over K.")),
            Theorem("single-window", "compatibleLabeling_iff_realizable",
                "Which unindexed face partitions occur",
                AssessedProvenance.FromRepo(Question, FleetCodes),
                "In every finite dimension, a collection Q of face partitions occurs as the "
                + "unindexed collection of a window of a tiling exactly when it has a bijective "
                + "labeling b ↦ Pᵦ by K such that b−y = c−w implies equivalent membership "
                + "of Fᵧ in Pᵦ and F𝑤 in P𝒸. The proposition concerns literal set equality."),
            Theorem("periodic-realization", "compatible_unique_periodic",
                "Periodic realization of a fixed compatible labeling",
                AssessedProvenance.FromRepo(Question, FleetCodes),
                "A compatible labeling by face partitions has a unique realization at zero among "
                + "tilings whose periods contain 4ℤᵈ. In arXiv:2611.09844v1, Kisielewicz's "
                + "Proposition 2.3(a,b) gives prior periodic realization of local fleet codes. "
                + "At fleet window origin v = z−1, the entry for (b,y) is membership of b−y+1 "
                + "in (T−v) ∩ {0,1,2,3}ᵈ, with 1 denoting the all-ones vector. The inner box "
                + "becomes z + {0,1,2}ᵈ. The Lean construction extends the origin indicator "
                + "from its residues and propagates C(3) = C(2) − C(1) + C(0) along each coordinate. "
                + "Uniqueness uses agreement on all residues and requires the labeling."),
            Theorem("compare-two-windows", "windowPartition_eq_iff",
                "When two shifts of a fixed tiling agree",
                AssessedProvenance.FromRepo(Question),
                "Write r(x) for the unique bit vector with x−r(x) in T. For signed words y,w, "
                + "the faces share a block at z exactly when r(z+1−y) = r(z+1−w). "
                + "The two literal collections at z and z′ are equal exactly when those "
                + "remainder equalities have the same truth value for every y,w."),
            Theorem("translation-rigidity", "windowPartition_constant_iff_coset",
                "Translation rigidity of the unindexed collection",
                AssessedProvenance.FromRepo(Question),
                "All shifts give the same collection exactly when T is a coset t+H of a "
                + "subgroup of index 2ᵈ. H is the period subgroup of both T and r and contains "
                + "2ᵈ times each coordinate unit vector. For the converse, constancy transports "
                + "remainder equality at every displacement with coordinates in [−2,2]. "
                + "Project a nearest-neighbor path onto tile origins. Consecutive projected "
                + "origins have such a displacement and both have remainder zero, so every "
                + "projected displacement lies in the period subgroup. All origins are in "
                + "one coset of that subgroup."),
            Paragraph(Text("For a given tiling whose origins do not form any lattice coset, the "
                + "rigidity theorem gives two shifts with distinct literal collections. A translate "
                + "such as the odd origins in dimension one has constant windows even though it "
                + "is not a subgroup. Dimension zero has one possible shift and one whole-cube "
                + "face block. Joint realization of collections prescribed at multiple shifts "
                + "lies beyond these results.")))));

    private static DocumentBlock.Describe Theorem(string id, string name, string title,
        AssessedProvenance provenance, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
