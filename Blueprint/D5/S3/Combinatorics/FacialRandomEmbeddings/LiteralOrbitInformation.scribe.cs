using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralOrbitInformationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orbit information of the literal signed-word experiment",
        H("Orbit information of the literal signed-word experiment"), Blocks(
            Describe.Lean(DescribeId.Create("full-pin-physical-product"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_full_pin_product"),
                H("Full pins at zero excess give the actual eighteen-letter product word space"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All eighteen native cap flags carry exactly one owned mark. The two-cap cyclic transport identifies literal marks with local ones; hence the fully pinned zero-excess ensemble has no extra conditions on these words."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("symmetric-word-tv-obstruction"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_symmetric_raw_tv_obstruction"),
                H("Cap-mask or cap-count observation loses raw-word information"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The eighteen distinct constant native cap words yield permutation-invariant singleton restrictions with an identical full mask and cap count. Every common word decoder has total variation error at least 17/18 against one such restriction, uniformly in the word length and pin set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-constant-class-experiment"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.sharp_constant_experiment"),
                H("Constant observation has a sharp finite-class minimax loss"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty finite set of indistinguishable labels the worst error is at least one minus the reciprocal number of labels, attained by a uniform label decision."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("histogram-orbit-exact"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.rawHistogram_iff_orbit"),
                H("The full tag histogram is exactly the permutation orbit invariant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality of histograms yields a site permutation by assembling independent fibre equivalences; site permutations preserve all counts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("histogram-common-word-inverse"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_histogram_sufficient_raw"),
                H("One histogram kernel restores all symmetric raw-word conditional laws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same uniform fibre law reconstructs the complete ordered words simultaneously over every nonempty permutation-invariant restriction of the physical ensemble. The result distinguishes count-to-mask sufficiency from full-word sufficiency."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-cap-orbit-count"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_orbit_count"),
                H("The number of unordered native cap classes is the exact stars-and-bars count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual eighteen-letter cap alphabet yields the number of multisets of the given word length, and every class has a legal literal physical representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-cap-symmetric-minimax"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation.literal_native_cap_symmetric_minimax"),
                H("Sharp raw-word minimax over every symmetric full-pin zero-excess restriction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sharp worst-case total variation error is one minus the reciprocal number of native cap orbits. Orbit-uniform laws force the lower bound, and equal-orbit weighting with uniform conditional words attains it over every nonempty permutation-invariant restriction. The decoder here ranges over the actual native cap alphabet words, identified with the full-pin physical ensemble."))), DescribeRole.Theorem))));
}
