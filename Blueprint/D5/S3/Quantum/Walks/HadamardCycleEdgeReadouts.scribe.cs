using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Walks;

internal sealed class HadamardCycleEdgeReadoutsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts";
    private static readonly LibraryNoteRef WalkSource =
        LibraryNoteRef.Create("D5/L/Entropy/donkerslootsondenheimersperling2026walks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact inversion of two mirror probability differences on a finite Hadamard cycle.",
        H("Hadamard cycle edge readouts through the first collision"),
        Blocks(
            Item("collisionPeriod", "Period of the right count",
                "On a cycle of positive size p, the additive order of 2 is d = p/gcd(p,2).",
                DescribeRole.Definition),
            Item("edgePosition", "Position at a given right count",
                "A path of length n with r right shifts ends at −n + 2r modulo p. "
                + "The two sampled sites x₀ and x₁ correspond to r = 0 and r = 1.",
                DescribeRole.Definition),
            Item("mirrorDifference", "Mirror probability difference",
                "At each sampled site x, subtract the probability in mode (1,−x) from the probability in mode (0,x). "
                + "Write Δ₀ and Δ₁ for these differences at x₀ and x₁.",
                DescribeRole.Definition),
            Item("amplitude_rows_before_collision", "Amplitude rows before collision",
                "For 2 ≤ n ≤ d, the two coin-zero amplitude rows are t(1,1) and t(n−1,n−3), with t = 1/(√2)ⁿ. "
                + "The signed coefficients with the common factor t removed obey the Hadamard update. "
                + "A left shift adds the two previous coefficients at the same right count, and a right shift "
                + "subtracts them at the preceding count. Localization supplies the initial coefficients at count zero. "
                + "At positive time the final left shift forces r < n. The cycle sums coefficients with equal endpoints, "
                + "and before collision each of the two sampled sites admits one count."),
            Item("amplitude_rows_at_collision", "Amplitude rows at the first collision",
                "For d ≥ 2 and n = d+1, the rows are t(1+s,1−s) and t(d,d−2), with s = (−1)^(d−1). "
                + "Counts 0 and d meet at x₀, while count 1 remains alone at x₁. "
                + "The count-d contribution comes from d right shifts followed by one left shift and adds coherently."),
            Item("mirror_equations_before_collision", "Mirror response before collision",
                "For 2 ≤ n ≤ d, put q = 2ⁿ. The equations are qΔ₀ = 2X and "
                + "qΔ₁ = 4(n−2)Z + 2(n−1)(n−3)X. Reflection and linearity give the response "
                + "(a²−b², 2ab) for an amplitude row (a,b)."),
            Item("mirror_equations_at_collision", "Mirror response at the first collision",
                "For d ≥ 2 and n = d+1 the equations are qΔ₀ = 4sZ and "
                + "qΔ₁ = 4(d−1)Z + 2d(d−2)X."),
            Item("coinZX_from_edges_before_collision", "Inverse before collision",
                "For 3 ≤ n ≤ d, compute X = qΔ₀/2 and then "
                + "Z = (qΔ₁ − 2(n−1)(n−3)X)/(4(n−2)). The denominator of the Z formula vanishes at n = 2."),
            Item("coinZX_from_edges_at_collision", "Inverse at the first collision",
                "For d ≥ 3 and n = d+1, compute Z = sqΔ₀/4 and then "
                + "X = (qΔ₁ − 4(d−1)Z)/(2d(d−2)). The denominator of the X formula vanishes at d = 2."),
            Item("equality_before_collision", "Maximizers before collision",
                "For 3 ≤ n ≤ d, a unit coin attains the circular entanglement bound exactly when both sampled "
                + "differences vanish. The response has rank two, and the maximizing rays satisfy c₁ = ±i c₀."),
            Item("equality_at_collision", "Maximizers at the first collision",
                "For d ≥ 3 and n = d+1, the two zero differences again characterize equality, "
                + "and the maximizing rays are exactly the circular rays."),
            Item("four_cycle_three_step_failure", "Full response on four sites at step three",
                "The responses at x₀ and x₁ are (−1/2,0) and (1/2,0). The other responses vanish. "
                + "Every response determinant is zero and the full response has rank one. A unit coin "
                + "attains the bound exactly when Z = 0."),
            Item("four_cycle_real_coin_maximizes", "A real maximizing coin on four sites",
                "At step three the real equal-weight unit coin (1,1)/√2 attains the bound and lies on neither circular ray.")
        )));

    private static DocumentBlock Item(string name, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(WalkSource), Blocks(Paragraph(Text(explanation))), role);
}
