using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class UrnThreeSamplePlateausDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact total-variation plateaus for three-sample urn mixtures",
        H("Exact total-variation plateaus for three-sample urn mixtures"), Blocks(
            Describe.Lean(DescribeId.Create("literal-three-urn-tv-plateaus"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.unbounded_unique_tv_plateaus"),
                H("The three-sample optimum has arbitrarily large consecutive plateaus"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal normalized hypergeometric rows admit a factored dual certificate. Uniform deletion constructs the same unique optimal observed count law at both consecutive sizes on the Pell orbit, for finite mixtures with rational weights. The physical necklace attachment is separate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-three-urn-exposed-mixture"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.exposed_mixture_identifiable"),
                H("The observed law identifies every ambient weight on the exposed face"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Only occupancy counts zero and the adjacent face endpoints can carry positive mass. An exact positive minor recovers all three normalized weights from the observed law, including the zero-weight knot boundary."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("urn-three-sample-all-arithmetic-knot-rays"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.FourPellRays.knot_iff_four_rays"),
                H("The urn chord's integer knots lie on exactly four even-unit rays"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer descent and a bounded seed check classify all arithmetic knot parameters. Three intervening exact rational TV plateaus are given separately. The all-length TV converse and arbitrary real mixture attachment are written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("urn-three-sample-exact-chord-tv-gap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.exact_chord_tv_gap"),
                H("The exact TV improvement equals normalized chord slack"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For first-coordinate-matched laws, the lower hull's dual evaluates the entire loss. Together with normalized_chord_slack and uniform deletion, this gives a written exact one-stray-row formula and a limiting gap distribution. The all-length formula and limiting distribution are not kernel-checked here."))), DescribeRole.Theorem))));
}
