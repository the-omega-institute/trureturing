using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Walks;

internal sealed class SymmetricCoinWalkEntanglementEqualityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality";
    private static readonly LibraryNoteRef WalkSource =
        LibraryNoteRef.Create("D5/L/Entropy/donkerslootsondenheimersperling2026walks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact equality for the full-mode geometric entanglement of a finite cycle walk.",
        H("Maximizing coins for finite Hadamard walks"),
        Blocks(
            Item("amplitudeRow", "Real basis-coin amplitudes",
                "At position x in mode zero, take the real parts of the actual walk amplitudes for basis coins (1,0) and (0,1).",
                DescribeRole.Definition),
            Item("responseRow", "Response to the initial coin",
                "If the basis amplitudes are a and b, the row is (a²−b², 2ab).",
                DescribeRole.Definition),
            Item("coinZX", "Measured Bloch coordinates",
                "For a unit coin the two coordinates are Z = |c₀|²−|c₁|² and X = 2 Re(conj(c₀)c₁).",
                DescribeRole.Definition),
            Item("response_difference", "Probability difference across a mirror pair",
                "The difference between the mode-zero probability at x and the mode-one probability at −x is the response row applied to the initial coin's (Z,X) coordinates.",
                DescribeRole.Theorem),
            Item("equality_iff", "Exact equality and mirror balance",
                "For every positive cycle size, time and unit coin, equality with the circular coin holds exactly when every mirror pair has equal probabilities. "
                + "Equivalently each response row annihilates (Z,X). The fixed pair masses follow from reflection and coin normalization in the original walk. "
                + "At a balanced profile, take a nonnegative optimal product factorization. If a vacuum coordinate vanishes, only that mode can contribute. "
                + "Using equal local coordinates on its mirror pair and vacuum factors elsewhere attains at least that value with every vacuum coordinate positive. "
                + "With the spectators fixed, the two-factor spectral root increases strictly when the pair product decreases at fixed pair sum. "
                + "The other pairs use the nonstrict comparison. Balanced profiles have equal individual probabilities, so phase invariance gives the converse.",
                DescribeRole.Theorem),
            Item("response_rank_two_iff", "Determinant criterion for rank two",
                "The response determinant is twice the amplitude determinant times the amplitude dot product. "
                + "Rank two occurs exactly when some two amplitude rows have nonzero determinant and nonzero dot product.",
                DescribeRole.Theorem),
            Item("equality_rank_one", "Maximizers when the response rows span a line",
                "Norm conservation ensures a nonzero amplitude row and therefore a nonzero response row. "
                + "When every two-row determinant vanishes, one equation suffices and its Bloch-sphere section is a great circle.",
                DescribeRole.Theorem),
            Item("equality_iff_circular_of_rank_two", "Maximizers when the response rows span the plane",
                "Two independent response equations force Z = X = 0. For a unit coin this means c₁ = ±i c₀, the two circular rays.",
                DescribeRole.Theorem),
            Item("equality_zero_one", "The initial and first-step maximizing loci",
                "At time zero the sole nonzero row is (1,0) at position zero. At time one it is (0,1) at position −1. "
                + "The maximizers consequently satisfy Z = 0 at time zero and X = 0 at time one, for every positive cycle size.",
                DescribeRole.Theorem),
            Item("all_times_iff_circular", "Maximizers common to every time",
                "Steps zero and one together force both measured Bloch coordinates to vanish. The two circular rays satisfy every response equation at every time.",
                DescribeRole.Theorem),
            Item("three_step_rows", "Explicit rows at step three",
                "On every cycle of size at least five, the amplitudes at positions −3, −1 and 1 are (1,1), (2,0) and (−1,1) "
                + "times a common factor 1/(√2)³. The only nontrivial position collisions in these computations would require p to divide 2 or 4.",
                DescribeRole.Theorem),
            Item("equality_three_iff_circular", "Step-three maximizers",
                "The rows at −3 and −1 have nonzero determinant and dot product. The two circular rays are the entire maximizing set at step three for p ≥ 5.",
                DescribeRole.Theorem)
        )));

    private static DocumentBlock Item(string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(WalkSource), Blocks(Paragraph(Text(explanation))), role);
}
