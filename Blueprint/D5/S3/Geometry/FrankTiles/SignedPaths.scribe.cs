using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class SignedPathsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/SignedPaths";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed digit paths and the Euclidean Frostman lower bound from prefix control.",
        H("Actual labelled paths and the Euclidean mass bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("digit-stream"),
                DeclarationHandle.Create(Module + ".DigitStream"),
                H("Infinite residue labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A digit stream is a function from the natural numbers to Digit."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-path"),
                DeclarationHandle.Create(Module + ".SignedPath"),
                H("Infinite paths in an allowed state set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A path consists of two infinite digit streams such that the terminal displacement of every chronological prefix, including the empty prefix, lies in the specified finite integer state set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stream-prefix"),
                DeclarationHandle.Create(Module + ".streamPrefix"),
                H("Chronological truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take the first n entries of both streams in order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-end-stream-succ"),
                DeclarationHandle.Create(Module + ".prefixEnd_stream_succ"),
                H("Consecutive path states"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The state at length n+1 is obtained from the length-n state by the signed forward displacement using the next two digit labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-prefix"),
                DeclarationHandle.Create(Module + ".pathPrefix"),
                H("Initial labels of an actual path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Restrict both streams of a signed path to their first n labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("continuous-stream-prefix"),
                DeclarationHandle.Create(Module + ".continuous_streamPrefix"),
                H("Continuity of truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The map to each fixed finite pair of words is continuous in the product topology."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-cylinder"),
                DeclarationHandle.Create(Module + ".pathCylinder"),
                H("Labelled cylinder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The symbolic cylinder of a finite pair p comprises all paths whose length-n prefix is exactly p."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-set-path-cylinder"),
                DeclarationHandle.Create(Module + ".measurableSet_pathCylinder"),
                H("Measurable symbolic cylinders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every fixed finite labelled path cylinder is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-point"),
                DeclarationHandle.Create(Module + ".pathPoint"),
                H("Real projection of a path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Map a signed path to the real digit expansion of the first stream."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-path-point"),
                DeclarationHandle.Create(Module + ".measurable_pathPoint"),
                H("Measurable real projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The projection from the signed path space to the real line is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("expansion-eq-prefix-add-tail"),
                DeclarationHandle.Create(Module + ".expansion_eq_prefix_add_tail"),
                H("Exact real scaling of a prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a prefix of length n, add the chronological integer prefix to the tail expansion and divide the entire sum by 3^n to obtain the real expansion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("expansions-of-path-sub"),
                DeclarationHandle.Create(Module + ".expansions_of_path_sub"),
                H("The path realizes the initial displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The real series of the two streams differ by exactly s. The finite prefix accounting leaves the bounded terminal displacement divided by 3^n, which tends to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-point-mem-overlap"),
                DeclarationHandle.Create(Module + ".pathPoint_mem_overlap"),
                H("Support in the actual overlap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The projected real point belongs to O_s, since the two streams give tile points differing by s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("level-scale"),
                DeclarationHandle.Create(Module + ".levelScale"),
                H("Euclidean generation scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The extended nonnegative real levelScale(n) is 3^(-n)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-controlled"),
                DeclarationHandle.Create(Module + ".PrefixControlled"),
                H("Mass control of finite cylinders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A measure has prefix control with nonnegative constants C and d when every length-n labelled cylinder has mass at most C·(3^(-n))^d."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("le-dim-h-overlap-of-exponential-cylinders"),
                DeclarationHandle.Create(Module + ".le_dimH_overlap_of_exponential_cylinders"),
                H("Euclidean lower bound from exponential masses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On SignedPath(k,s,S) let μ be a probability measure. Suppose a real rate r ≥ 1 and finite nonnegative C satisfy μ(cylinder p) ≤ C·r^(-n) for every labelled prefix p of length n. Then the ordinary Euclidean Hausdorff dimension of O_s is at least log(r)/log(3), in the extended nonnegative-real codomain of dimH.")),
                    Paragraph(Text("The real pushforward is supported on O_s. For any U of diameter at most 3^(-n), use its closure and the uniform entering-prefix count. At most (floor(1+diam K_k)+1)·|S| labelled cylinders can contribute. The resulting mass is bounded by this constant times C·r^(-n). For α=log(r)/log(3)>0 and 0<diam U≤1, choose n with diam U≤3^(-n)≤3·diam U. This gives a Frostman estimate proportional to (diam U)^α. Diameter zero follows by shrinking scales. The scaled probability is dominated by α-dimensional Hausdorff measure and assigns positive mass to O_s. The case r=1 has the trivial zero lower bound."))),
                DescribeRole.Theorem))));
}
