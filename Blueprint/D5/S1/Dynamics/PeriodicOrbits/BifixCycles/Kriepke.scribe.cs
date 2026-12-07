using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.PeriodicOrbits.BifixCycles;

internal sealed class KriepkeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke";
    private static LibraryNoteRef Thesis => LibraryNoteRef.Create("D5/L/ConceptDynamics/kriepke2026shift");
    private static LibraryNoteRef Composition => LibraryNoteRef.Create("D5/L/ConceptDynamics/lyuzhengyuanhu2026shift");
    private static LibraryNoteRef PriorCounts => LibraryNoteRef.Create("D5/L/ConceptDynamics/zhaotangwang2026shift");

    private static Formula N => F.Id("n");
    private static Formula M => F.Id("m");
    private static Formula W => F.Id("w");
    private static Formula V => F.Id("v");
    private static Formula X => F.Id("x");
    private static Formula S => F.Id("s");
    private static Formula R => F.Id("r");
    private static Formula L => F.Id("l");
    private static Formula A => F.Id("a");
    private static Formula T => F.Id("t");
    private static Formula DLength => F.Id("d");
    private static Formula Cyclic => Call("ZMod", N);
    private static Formula Bits => Call("ZMod", D(2));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Words => Seq(Call("Fin", M), To, Sp, Bits);
    private static Formula States => Seq(Cyclic, To, Sp, Bits);
    private static Formula Paren(Formula body) => Seq(Left, Open, body, Right, Close);
    private static Formula Call(string name, Formula argument) =>
        Seq(Operatorname, Grp(F.Id(name)), Paren(argument));
    private static Formula Pair(Formula a, Formula b) => Seq(a, Comma, Sp, b);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, type, Comma, Sp, body);
    private static Formula Some(Formula variable, Formula type, Formula body) =>
        Seq(Exists, Sp, variable, Colon, type, Comma, Sp, body);
    private static Formula IsBifixFree(Formula w) => Call("BifixFree", w);
    private static Formula Reference => Call("reference", M);
    private static Formula Update(Formula w) => Call("update", Pair(N, w));
    private static Formula Fixed(Formula w) => Call("fixedCount", Pair(Update(w), T));
    private static Formula Cycles(Formula w) => Call("card", Call("Orbits", Pair(Update(w), DLength)));
    private static Formula PositiveDimension(Formula formula) => All(N, Naturals,
        Seq(D(0), Lt, Sp, N, Implies, Sp, formula));

    private static Formula BifixStatement => All(M, Naturals, All(W, Words,
        Seq(IsBifixFree(W), Iff, Sp, Paren(All(L, Naturals,
            Seq(D(0), Lt, Sp, L, Lt, Sp, M, Implies, Sp, Some(A, Call("Fin", L),
                Seq(Call("w", A), Neq, Sp, Call("w", Seq(M, Minus, L, Plus, A))))))))));
    private static Formula ReferenceStatement => All(M, Naturals, All(R, Call("Fin", M),
        Seq(Call("reference", Pair(M, R)), Eq,
            Call("indicator", Seq(R, Plus, D(1), Eq, M)))));
    private static Formula UpdateStatement => All(N, Naturals, All(M, Naturals, All(W, Words,
        All(X, States, All(S, Cyclic, Seq(Call("update", Pair(N, Pair(W, Pair(X, S)))), Eq,
            Call("x", S), Plus, Call("indicator", All(R, Call("Fin", M),
                Seq(Call("x", Seq(S, Plus, D(1), Plus, R)), Eq, Call("w", R))))))))));
    private static Formula FixedStatement => PositiveDimension(All(M, Naturals, All(Seq(W, Sp, V),
        Words, Seq(D(2), Leq, Sp, M, Implies, Sp, IsBifixFree(W), Implies, Sp, IsBifixFree(V),
            Implies, Sp, All(T, Naturals, Seq(Fixed(W), Eq, Fixed(V)))))));
    private static Formula CycleStatement => PositiveDimension(All(M, Naturals, All(W, Words,
        Seq(D(2), Leq, Sp, M, Implies, Sp, IsBifixFree(W), Implies, Sp, All(DLength, Naturals,
            Seq(D(0), Lt, Sp, DLength, Implies, Sp, Cycles(W), Eq, Cycles(Reference)))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bifix-free cyclic binary updates have word-independent fixed-point and cycle counts.",
        H("Kriepke’s bifix-free cycle conjecture"),
        Blocks(
            Definition("bifix-free", "BifixFree", "Bifix-free words", BifixStatement,
                "The two compared letters lie in the prefix and suffix of the same nonzero proper length. "
                + "Indices of a word are numbered from zero."),
            Definition("reference-word", "reference", "The reference word", ReferenceStatement,
                "The indicator is valued in ZMod 2. This is the word of m−1 zeros followed by one."),
            Definition("cyclic-update", "update", "Actual cyclic update", UpdateStatement,
                "The indicator adds one precisely when the word occurs at s+1, …, s+m in the input. "
                + "The offset is read in ZMod n and the addition of the indicator is in ZMod 2."),
            Describe.Lean(
                DescribeId.Create("word-independent-fixed-counts"),
                DeclarationHandle.Create(Module + ".fixed_count_eq"),
                H("Fixed points of every iterate"),
                StatementSource.FromAuthor(Disp(FixedStatement)),
                AssessedProvenance.FromRepo(Thesis, Composition, PriorCounts),
                Blocks(
                    Paragraph(Text(
                        "Dimension positivity is represented in Lean by the NeZero n instance. "
                        + "For equal-length bifix-free words w and v, the number of states fixed by "
                        + "the t-th iterate is equal for every natural t, including zero, when m ≥ 2. Complementing "
                        + "every bit intertwines a word’s update with its complemented word’s update "
                        + "and preserves bifix-freeness, so the final bit can be taken to be one.")),
                    Paragraph(Text(
                        "A mask with j+1 blocks has j prefix blocks with an unconstrained final position "
                        + "and then a full word. Two overlapping placements whose starts differ by a "
                        + "nonmultiple of m would force a proper border, using the terminal full block "
                        + "of one of the two masks. For cyclic offsets reaching the same coordinate, "
                        + "subtract the smaller offset from the larger. The difference is a lift of the "
                        + "start gap within the earlier mask, so the overlap lemma forces equal residues. "
                        + "This argument includes two offsets in the same mask and arbitrarily many wraps.")),
                    Paragraph(Text(
                        "For any finite family of placements, unequal residues at one constrained "
                        + "coordinate give an empty intersection. Otherwise restriction to the coordinates "
                        + "outside the union U gives exactly 2 to the power n−|U| assignments. Both cases "
                        + "depend only on the placements and lengths. Finite inclusion–exclusion gives "
                        + "the cardinality of each exact profile of mask occurrences.")),
                    Paragraph(Text(
                        "After one update the (j+1)-block indicator is the sum of its former value and "
                        + "the former (j+2)-block indicator. A present input mask forbids changes at "
                        + "prefix positions. For a present output mask the last changed prefix position "
                        + "would give a proper border, with a separate check on the terminal bit. "
                        + "Pascal’s rule gives binomial coefficients reduced in ZMod 2. "
                        + "A state is fixed precisely when the weighted mask indicators sum to zero "
                        + "at every site. The exact-profile counts therefore give every fixed-point count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("kriepke-conjecture"),
                DeclarationHandle.Create(Module + ".result"),
                H("Equality of actual cycle counts"),
                StatementSource.FromAuthor(Disp(CycleStatement)),
                AssessedProvenance.FromRepo(Thesis, Composition, PriorCounts),
                Blocks(Paragraph(Text(
                    "OrbitCounting.delta_fixed_count recovers each period-weighted multiplicity "
                    + "from fixed-point counts. Cancelling the positive period and applying "
                    + "OrbitCounting.multiplicity_eq_orbit_card gives the literal cardinality "
                    + "of the actual oriented cycles modulo the choice of starting point. "
                    + "The dimension can be divisible by m, where the updates are noninvertible. "
                    + "Zhao–Tang–Wang’s Section IV-B counts base-mask fixed points in the range 2 ≤ m < n with m ∤ n."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kriepke-2026-bifix-free-cycle-counts"), ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/PeriodicOrbits/OrbitCounting"))]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Thesis),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Definition);
}
