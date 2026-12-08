using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FundamentalBijection;

internal sealed class MaoFoaticTableFourRemainingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.";
    private const string Shared = "D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/mao2026foatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five pointwise telescoping identities from Mao's Table 4, together with the alternate potentials in its caption.",
        H("Mao's remaining telescoping identities for inversion and rotation"),
        Blocks(
            Paragraph(Text("For every positive paper size N, Lean uses Fin (n + 1) with N = n + 1. Each paper label is its Lean index plus one. The canonical Foata map F begins each cycle at its maximum and concatenates all cycles, including fixed points, in increasing order of their maxima. Its inverse cuts the word at left-to-right maxima.")),
            Paragraph(Text("Write I for permutation inversion and J for label reversal. The paper's half-turn Q² is "),
                Ref(Shared + "rotation"), Text(", the antidiagonal reflection D is "),
                Ref(Shared + "antidiagonal"), Text(", and the composition for an ordered pair of actions is "),
                Ref(Shared + "foatic"), Text(". A and B are the first and last fixed-point indicators.")),
            Definition("conjugatedInversion", "Inverting the Foata word", "V applies F, then I, then the inverse of F."),
            Definition("conjugatedRotation", "Rotating the Foata word", "U applies F, then Q², then the inverse of F."),
            Definition("inversionDihedral", "The inversion–dihedral Foatic action", "T6 uses the ordered pair (I, D), applying V followed by D."),
            Definition("rotationInversion", "The rotation–inversion Foatic action", "T10 and T12 use the ordered pair (Q², I), applying U followed by I."),
            Definition("rotationRotation", "The rotation–rotation Foatic action", "T11 and T13 use the ordered pair (Q², Q²), applying U followed by Q²."),
            Definition("pointCount", "Counting a predicate on positions", "Count the positions satisfying the decidable predicate as an integer. This is the sum of its integer indicators.", false),
            Definition("excedances", "Strict excedances", "E counts positions i with i less than p(i)."),
            Definition("weakExcedances", "Weak excedances", "W counts positions i with i at most p(i)."),
            Definition("deficiencies", "Strict antiexcedances", "H counts positions i with p(i) less than i."),
            Definition("IsLeftMaximum", "Left-to-right maximum predicate", "At position i, every earlier position j has p(j) strictly less than p(i)."),
            Definition("IsRightMinimum", "Right-to-left minimum predicate", "At position i, every later position j has p(j) strictly greater than p(i)."),
            Definition("leftMaxima", "Left-to-right maxima", "L counts positions satisfying the left-to-right maximum predicate."),
            Definition("rightMinima", "Right-to-left minima", "M counts positions satisfying the right-to-left minimum predicate."),
            Result("deficiencies_conjugatedRotation", "Antiexcedances under Foata-conjugated rotation",
                "Mao Lemma 5.2 identifies antiexcedances with descents of the canonical Foata word. At the end of a cycle, the closing edge returns to its maximum, while the next block starts at a larger maximum. Hence the descending adjacent pairs are precisely the strict descending graph edges. Reverse-complement sends each descending edge (a,b) to (J(b),J(a)), giving a bijection.",
                Invariant("H"), true),
            Result("rightMinima_conjugatedRotation", "Right-to-left minima under Foata-conjugated rotation",
                "This is Mao Proposition 5.8 applied to the canonical word. A right-to-left minimum lies on or below the diagonal by cardinality. A strict minimum remains a minimum at its reflected edge, since any obstructing graph point would also be a descending edge and would reflect back to an obstruction. A diagonal minimum is a fixed point whose canonical word has all smaller labels before it and all larger labels after it. Reverse-complement preserves this property at its reflected label. Together these give a bijection of minima.",
                Invariant("M"), true),
            Result("table4_row6", "Table 4 row 6, inversion–dihedral",
                "The canonical word begins with label 1 exactly when its permutation fixes 1 and ends with N exactly when it fixes N. Word inversion preserves these endpoint conditions. D exchanges the two endpoints, so A(T6(p)) = B(p).",
                Identity(6, "A", false, false),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row6"),
                    ResolutionKind.Proved, [DeclarationHandle.Create(Prefix + "table4_row6_caption")])),
            Result("table4_row6_caption", "Table 4 caption, alternate potential for row 6",
                "The same endpoint exchange also gives B(T6(p)) = A(p), yielding the potential negative B.",
                Identity(6, "B", true, false)),
            Result("table4_row5_caption", "Table 4 caption, alternate potential for row 5",
                "For the existing inversion–rotation action T5, rotation after V gives B(T5(p)) = A(p). This verifies the caption's second potential for the already established row 5.",
                Identity(5, "B", true, false)),
            Result("table4_row10", "Table 4 row 10, rotation–inversion",
                "By Mao Lemmas 5.1 and 5.2, E(I(U(p))) = H(U(p)) = H(p). Every position contributes to exactly one of H and W, so W(p) + H(p) = N.",
                Identity(10, "E", false, true),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row10"),
                    ResolutionKind.Proved)),
            Result("table4_row11", "Table 4 row 11, rotation–rotation",
                "By Mao Lemmas 5.1 and 5.2, E(Q²(U(p))) = H(U(p)) = H(p). The weak excedances and antiexcedances partition the positions, so W(p) + H(p) = N.",
                Identity(11, "E", false, true),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row11"),
                    ResolutionKind.Proved)),
            Result("table4_row12", "Table 4 row 12, rotation–inversion",
                "Transposing the permutation graph exchanges right-to-left minima with left-to-right maxima. Mao Proposition 5.8 gives M(U(p)) = M(p), so L(I(U(p))) = M(p).",
                Identity(12, "L", false, false),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row12"),
                    ResolutionKind.Proved)),
            Result("table4_row13", "Table 4 row 13, rotation–rotation",
                "Rotating the permutation graph exchanges right-to-left minima with left-to-right maxima. Mao Proposition 5.8 gives M(U(p)) = M(p), so L(Q²(U(p))) = M(p).",
                Identity(13, "L", false, false),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mao-2026-foatic-table4-row13"),
                    ResolutionKind.Proved)),
            Paragraph(Text("Each equality holds pointwise at every positive size. Its differences telescope on every orbit. The averages are N for rows 10 and 11, and zero for rows 6, 12 and 13. The earlier Foatic literature establishes orbit averages. Table 4 asks for the displayed pointwise potentials."))),
        []));

    private static DocumentBlock Definition(string declaration, string title, string prose, bool literature = true) =>
        Describe.Lean(DescribeId.Create("mao-table4-rest-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Result(string declaration, string title, string prose,
        Formula formula, bool literature = false, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("mao-table4-rest-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(formula),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem, resolution);

    private static Formula At(string name, Formula p) => new Formula.Apply(F.Id(name), [p]);
    private static Formula Action(int row) =>
        new Formula.Apply(new Formula.Subscript(F.Id("T"), Num(row)), [Pi]);
    private static Formula Difference(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Sum(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Quantified(Formula a, Formula b) =>
        Disp(Seq(Forall, Sp, F.Id("N"), Sp, Ge, Sp, D(1), Comma, Sp, Forall, Sp, Pi, Sp,
            InMacro, Sp, new Formula.Subscript(F.Id("S"), F.Id("N")), Comma, Sp,
            new Formula.Relation(a, FormulaRelationOperator.Equal, b)));

    private static Formula Invariant(string stat) =>
        Quantified(At(stat, At("U", Pi)), At(stat, Pi));

    private static Formula Identity(int row, string stat, bool negative, bool sizeConstant)
    {
        Formula left = sizeConstant ? Sum(At("W", Pi), At("E", Pi))
            : stat == "L" ? Difference(At("L", Pi), At("M", Pi))
            : Difference(At("A", Pi), At("B", Pi));
        Formula right = negative
            ? Difference(Seq(Minus, At(stat, Pi)), Seq(Open, Minus, At(stat, Action(row)), Close))
            : Difference(At(stat, Pi), At(stat, Action(row)));
        if (sizeConstant)
            right = Sum(right, F.Id("N"));
        return Quantified(left, right);
    }
}
