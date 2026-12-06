using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1221Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1221";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cayley words avoiding 1221",
        H("Cayley words avoiding 1221"),
        Blocks(
            Paragraph(Text("The 1221 component of Song's Problem 10.2 asks for the species of Cayley words avoiding the scattered pattern with two equal larger letters between two equal smaller letters. Exact rank means that every letter of the prescribed initial alphabet occurs. The unique rank-zero word is empty.")),
            Describe.Lean(
                DescribeId.Create("avoids-insert-min"), DeclarationHandle.Create(Module + ".avoids_insertMin_iff"),
                H("Legal minimum insertion"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Insert one or more copies of a new minimum into a ranked word. The result avoids 1221 exactly when the old word avoids 1221 and the old letters between the first and last inserted minima are pairwise distinct. A single occupied gap gives the empty factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decompose-on"), DeclarationHandle.Create(Module + ".decomposeOn"),
                H("Minimum deletion and reassembly"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("On any finite chain, delete the full minimum fiber and lower the remaining ranks by one. The result is an avoider together with a nonempty mask satisfying the distinct-factor condition. Reinsert the minima at the marked positions and raise all other ranks by one to recover the original word."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decompose-natural"), DeclarationHandle.Create(Module + ".decompose_natural"),
                H("Naturality"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("The equivalence commutes with increasing bijections of positions. The masks and reduced words are transported using the induced orders."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("distinct-factor"), DeclarationHandle.Create(Module + ".distinctFactor_iff_B_le"),
                H("The repeated-letter profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("At each cut the profile is the largest one-based left endpoint of an equal pair in the prefix. It has value zero when the prefix has no equal pair. The factor between two ordered gaps is distinct exactly when the profile at the last gap is at most the first gap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("profile-transition"), DeclarationHandle.Create(Module + ".B_insertMin_cut"),
                H("Updating the profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Pull the cut back by subtracting the number of inserted minima in its prefix. Relocate the resulting old profile to the new positions, fixing zero. The updated profile is the maximum of that value and the position of the penultimate minimum in the prefix, with the latter contribution zero until two minima occur."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("profile-weights"), DeclarationHandle.Create(Module + ".weight_eq_card"),
                H("Counting by exact rank and profile"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Start with weight one on the empty profile at length and rank zero. At each positive rank, sum the previous weights over shorter profiles, multiplying each weight by the number of masks that satisfy the gap bound and produce the specified output profile. The resulting weights equal the avoider counts for every length, rank, and profile."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ranked-egf"), DeclarationHandle.Create(Module + ".coeff_avoidanceEGF"),
                H("Rank-refined coefficients"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Summing the profile weights gives the exact-rank count. The coefficient of degree n and rank degree k in the exponential generating series is that count divided by n factorial, for every n and k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unranked-egf"), DeclarationHandle.Create(Module + ".coeff_unrankedEGF"),
                H("Coefficients of the avoidance species"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(Paragraph(Text("Setting the rank variable to one sums all exact ranks. The degree n coefficient is the total number of 1221-avoiding Cayley words on n ordered positions divided by n factorial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Determination of Cay(1221)"), StatementSource.WithoutFormula(), Provenance(),
                Blocks(
                    Paragraph(Text("Minimum deletion is a natural equivalence on finite chains. The extreme-gap inequality characterizes legal insertion, and the prefix update describes the reconstructed word at each cut.")),
                    Paragraph(Text("Restricting the same deletion equivalence to an output profile gives the recurrence by mask size and parent profile. The resulting weights count each profile fiber and determine every coefficient of the rank-refined and ordinary exponential generating series."))),
                DescribeRole.Theorem))));

    private static AssessedProvenance Provenance() =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"));
}
