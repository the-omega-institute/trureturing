using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class SpectrumFormulaDocument : IScribeDocumentDefinition
{
    private const string Family = "D5/S3/Combinatorics/AdditiveTripleSpectrum/";
    private const string Module = Family + "SpectrumFormula";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The arbitrary-component additive triple spectrum is given by feasible template partitions and bounded weighted sums.",
            "evidence-not-specified-by-formal-manifest"),
        H("An exact finite criterion for the additive triple spectrum"),
        Blocks(
            Paragraph(Text("Johnson and Ravi’s Problem 7.6 asks which ordered triple counts occur in V = (ZMod 3)ⁿ for sets A and B of sizes s and t, when B is the union of at most k pairwise disjoint affine flats of possibly different dimensions. The finite criterion uses the dimension list, the equalities among images of template differences, and a bounded sum of shift weights.")),
            Node("template-finset", "flatTemplateFinset", "Finite set of template points",
                "The point finset T consists of the elements of the fixed coordinate template union for the chosen dimension list."),
            Node("template-difference", "TemplateDifference", "Type of template differences",
                "The elements are vectors in the finite support of differences y − x for x and y in T. An element represents one difference vector, and its multiplicity is recorded separately in the weight of T."),
            Node("singleton-zero", "HasSingletonZero", "Singleton zero block",
                "The support must contain zero and the block containing it must consist only of zero. When T is nonempty and the partition is realized by a linear map, this is equivalent to injectivity of the map on T."),
            Node("block-weight", "blockWeight", "Weight of one partition block",
                "For each block C of the setoid on the difference support, sum the ordered-pair weights in T of all differences belonging to C. When a linear map realizes the partition and is injective on T, this is the weight of the single image shift indexed by C."),
            Node("partition-realizes", "PartitionRealizes", "Finite test for a fixed partition",
                "The zero block must be a singleton, and the integer rank count of maps realizing the exact equality pattern must be positive. Put m equal to the number of blocks. There must be a subset J of distinct blocks and a natural number q at most 3^n − m with |J| + q = s and the sum of the weights of J equal to z. Each chosen block supplies one shift. The other q shifts come from outside the image support and have weight zero."),
            Describe.Lean(DescribeId.Create("exact-finite-spectrum"),
                DeclarationHandle.Create(Module + ".exists_tripleCount_iff_partitionRealizes"),
                H("Attainable counts for at most k disjoint affine flats"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGeometry/johnson2026additive")),
                Blocks(
                    Paragraph(Text("For natural n, s, t, k and z with t > 0, there exist finite sets A and B in V with |A| = s, |B| = t, a disjoint affine-flat decomposition of B with at most k components, and exactly z ordered triples (a, b, b′) satisfying a + b = b′ if and only if some dimension list of length 1 ≤ ℓ ≤ k has d(i) ≤ n for every i and sum of 3^d(i) equal to t, and some partition of its template difference support passes the finite test above.")),
                    Paragraph(Text("In the forward direction the affine-flat decomposition gives a translated linear template image. Translation preserves each shift weight, and the linear map induces the required partition. In the reverse direction positivity supplies a single realizing map, the singleton zero block gives injectivity on T, and the bounded selection yields a shift set A of the correct size together with the image union B.")),
                    Paragraph(Text("Problem 7.6 assumes n ≥ 1, 1 ≤ s, t ≤ 3^n and k ≥ 1. The Lean equivalence also covers n = 0. In that dimension the same size bounds force s = t = 1, and for k ≥ 1 the unique choice A = B = {0} gives the sole count 1. The rank and bounded-sum criterion determines the value set by finite enumeration of dimension lists, partitions and selections.")),
                    Paragraph(Text("For the selection step, take the product with one factor (1 + XY^W) per block of weight W and 3^n − m factors (1 + X). Positivity of the coefficient at (s, z) expresses the same selection condition by "),
                        Ref(Family + "DifferenceWeights.weightPolynomial_coeff_pos_iff_fiberCounts"), Text("."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("johnson-ravi-2026-additive-triple-spectrum"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
