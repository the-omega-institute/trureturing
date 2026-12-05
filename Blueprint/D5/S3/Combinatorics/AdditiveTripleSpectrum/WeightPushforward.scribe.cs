using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class WeightPushforwardDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "An injective image pushes ordered difference weights forward by summing over difference fibers.",
            "evidence-not-specified-by-formal-manifest"),
        H("Difference weights under additive maps"),
        Blocks(
            Node("difference-support", "differenceSupport", "Support of the ordered differences", DescribeRole.Definition,
                "For a finite set T in an additive group, the support consists of the shifts y − x attained by some ordered pair (x, y) in T × T."),
            Node("pushforward-sum", "differenceWeight_image_eq_sum", "Weight of an image shift", DescribeRole.Theorem,
                "For an additive homomorphism L injective on T, the weight of the image set L(T) at a is the sum of the template weights over all differences d of T with L(d) = a. Injectivity on T makes each ordered pair of image points lift uniquely."),
            Node("zero-off-image-support", "differenceWeight_image_eq_zero", "Weight outside the image of the support", DescribeRole.Theorem,
                "Under the same injectivity condition, any shift outside the image of the difference support has weight zero."),
            Node("injectivity-criterion", "injOn_iff_no_nonzero_difference_sent_to_zero", "Injectivity from the differences mapped to zero", DescribeRole.Theorem,
                "An additive homomorphism is injective on T exactly when every difference d of T with L(d) = 0 satisfies d = 0. A collision of images of distinct points would produce a nonzero difference mapped to zero."),
            Node("zero-in-support", "zero_mem_differenceSupport", "Zero belongs to the support of a nonempty set", DescribeRole.Theorem,
                "When T is nonempty, any point of T paired with itself supplies the zero difference."),
            Node("translation", "differenceWeight_translate", "Translation preserves the weight of each shift", DescribeRole.Theorem,
                "In an additive commutative group, translating T by b keeps its weight at every shift a. Translating both entries of an ordered pair preserves their difference."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
