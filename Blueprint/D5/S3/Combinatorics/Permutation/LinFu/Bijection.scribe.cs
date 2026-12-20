using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu;

internal sealed class LinFuBijectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/LinFu/Bijection.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/linfu2021inversionascent");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One all-order bijection jointly preserves the four statistics of Lin and Fu Conjecture 4.2.",
        H("The Lin–Fu four-statistic bijection"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-equivalence"),
                DeclarationHandle.Create(Prefix + "linFuEquiv"),
                H("The permutation-to-sequence equivalence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix a natural number n. The source consists of permutations p of 1 through n. The forbidden occurrence uses zero-based positions i, i+1, j, k with i+1 < j < k < n and values p[j] < p[i] < p[i+1] < p[k]. The target consists of length-n lists e with 0 ≤ e[i] ≤ i and no positions i < j < k with e[i] = e[j] > e[k]. Both families contain the empty list at n = 0.")),
                    Paragraph(Text("Cut the permutation at its minimum, standardize the two factors, and keep the ordered split of their labels. Recursion on the two factors gives an increasing ordered tree with increasing leaves. The threshold correction on the right factor compensates for reattaching it and preserves the weighted statistic needed for right maxima. The inverse reads the canonical tree cut, undoes the correction and restores both label sets.")),
                    Paragraph(Text("The sequence equivalence encodes successive deletions of the initial zero by the ordered sequence of tree expansions. Its inverse uses the expansion slots to restore the changed zeros. Compose the permutation-to-tree equivalence with the inverse of this sequence-to-tree equivalence. The inverse of the composite runs these two equivalences in the opposite directions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lin-fu-conjecture-four-two"),
                DeclarationHandle.Create(Prefix + "linFu_conjecture_4_2"),
                H("Lin and Fu Conjecture 4.2"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every n ≥ 0 there is an equivalence f between the two avoidance classes such that for every permutation p, the ordered quadruple (rmin(p), lmin(p), rmax(p), asc(p)) equals (zero(f(p)), max(f(p)), rmin(f(p)), rep(f(p))). The same f serves for all four coordinates and all members of the source at that order.")),
                    Paragraph(Text("The permutation records are strict right minima, strict left minima and strict right maxima. Ascents use adjacent positions. On the sequence side, zero counts zeros, max counts zero-based positions with e[i] = i, rmin counts positions strictly smaller than every entry to their right, and rep counts positions whose value appeared earlier.")),
                    Paragraph(Text("The common tree readouts are root degree, depth of the largest label, the threshold-zero weighted count C, and one less than the number of leaves. The fourth readout is zero for the singleton root. The zero-threshold argument also gives zero right minima for the empty sequence. Transport along the equivalence gives equality of the joint distributions.")),
                    Paragraph(Text("Lin and Fu pose the joint equidistribution in §4, p. 11 of arXiv:2003.11813v1. Beaton and Britt restate it as Conjecture 1.4. Their Theorem 1.6 gives the projection to right minima, left minima and ascents on the permutation side. The weighted tree count supplies the right-maxima and sequence-right-minima comparison in the equivalence above."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-fu-2021-four-statistic-bijection"), ResolutionKind.Proved))),
        []));
}
