using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DeBruijn;

internal sealed class PathUniqueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Words/DeBruijn/PathUnique";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Combinatorics/caoweizhang2026debruijn");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strict threshold coloring improves the extremal density of path-unique de Bruijn subgraphs.",
        H("A Quadratic Gain for Path-Unique de Bruijn Subgraphs"),
        Blocks(
            Paragraph(Text(
                "A vertex is a word of length d over the q-letter alphabet. Positions and letters start "
                    + "at zero. A word of length d+1 represents the directed edge from its length-d prefix "
                    + "to its length-d suffix.")),
            Describe.Lean(
                DescribeId.Create("overlap-edge"),
                DeclarationHandle.Create(Module + ".endpoints_iff_overlap"),
                H("The edge word of an overlapping pair"),
                StatementSource.FromAuthor(OverlapFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The first d letters are the source vertex, and the final letter comes from the target "
                        + "vertex. The overlap identity then fixes the target at every other position."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-walks"),
                DeclarationHandle.Create(Module + ".strict_edges_path_unique"),
                H("Uniqueness of walks of every positive length"),
                StatementSource.FromAuthor(Disp(Seq(Parameters(Q, Dim, A),
                    Call("PathUnique", Edges), Dot))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "A word with a unique maximum at position j receives color d-1-j. A unique maximum "
                            + "in position zero with letter less than a receives color d. A word with a tied "
                            + "maximum receives color zero. The selected edge set E retains exactly the edges "
                            + "whose color increases strictly.")),
                    Paragraph(Text(
                        "The color range bounds the length of any walk by d. For a walk of length k at time t, "
                            + "the letter at position i is the initial letter at t+i if t+i is less than d. "
                            + "Otherwise it is the terminal letter at t+i-k. These two cases determine every "
                            + "intermediate vertex for a fixed positive length and fixed endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-edge-count"),
                DeclarationHandle.Create(Module + ".strict_edges_card_lower"),
                H("Two disjoint classes of increasing edges"),
                StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each interior position and each maximum letter r, deletion at that position "
                            + "leaves d independent letters below r. The maximum survives in both endpoints "
                            + "and moves one place toward the front, increasing the color.")),
                    Paragraph(Text(
                        "If the first letter is at least a, the second is r below a, and all further letters "
                            + "are below r, the colors are d-1 and d. The first letter has q-a choices and "
                            + "the remaining d-1 letters give the second power sum. The position of the "
                            + "unique global maximum distinguishes the two classes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-density-bound"),
                DeclarationHandle.Create(Module + ".threshold_density_lower"),
                H("A finite bound with a vanishing error"),
                StatementSource.FromAuthor(FiniteDensityFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The extremal count is the maximum cardinality of a path-unique edge set. Its "
                            + "normalization rho divides by the q^(d+1) available edge words.")),
                    Paragraph(Text(
                        "Take a equal to q minus the integer quotient of q by 2d. For the two power sums, "
                            + "telescoping consecutive powers gives the integral leading term with an error "
                            + "bounded by the last power. Bernoulli's inequality gives a lower bound of "
                            + "one half for (a/q)^d. Integer division contributes an additional error "
                            + "bounded by 1/q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quadratic-density-gain"),
                DeclarationHandle.Create(Module + ".result"),
                H("The lower limit over all alphabet sizes"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The finite error tends to zero for every fixed dimension. Lemma III.2 of Cao, Wei "
                        + "and Zhang identifies the limit of the normalized extremal count with M(d). "
                        + "The improvement applies to the lower bound on M(d)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cao-wei-zhang-debruijn-quadratic-gain"),
                    ResolutionKind.Proved)))));

    private static Formula Q => F.Id("q");
    private static Formula Dim => F.Id("d");
    private static Formula A => F.Id("a");
    private static Formula R => F.Id("r");
    private static Formula Edges => Call("E", Q, Dim, A);
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula DimMinusOne => Seq(Dim, Minus, D(1));
    private static Formula LowerBound => Seq(
        new Formula.Fraction(DimMinusOne, Seq(Dim, Plus, D(1))), Plus,
        new Formula.Fraction(D(1), Seq(D(4), new Formula.Power(Dim, D(2)))));
    private static Formula Density => Call("rho", Q, Dim);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Paren(Formula formula) => Seq(Open, formula, Close);

    private static Formula Parameters(params Formula[] variables)
    {
        var items = new List<Formula> { Forall, Sp };
        for (int i = 0; i < variables.Length; i++)
        {
            if (i != 0)
                items.Add(Comma);
            items.Add(variables[i]);
        }
        items.AddRange([Sp, InMacro, Sp, Naturals, Comma, Sp]);
        return Seq([.. items]);
    }

    private static Formula OverlapFormula()
    {
        Formula u = F.Id("u");
        Formula v = F.Id("v");
        Formula e = F.Id("e");
        Formula i = F.Id("i");
        Formula vertices = Seq(new Formula.Power(Paren(Call("Fin", Q)), Dim));
        Formula letterType = new Formula.Power(Paren(Call("Fin", Q)), Seq(Dim, Plus, D(1)));
        return Disp(new Formula.Aligned([
            Seq(Parameters(Q, Dim), D(0), Sp, Lt, Sp, Dim, Sp, Implies, Sp,
                Forall, Sp, u, Comma, v, Sp, InMacro, Sp, vertices, Comma),
            Seq(Paren(Seq(Exists, Bang, Sp, e, Sp, InMacro, Sp, letterType, Comma, Sp,
                Call("prefix", e), Eq, u, Sp, Land, Sp, Call("suffix", e), Eq, v)),
                Sp, Iff, Sp, Forall, Sp, i, Sp, InMacro, Sp, Call("Fin", DimMinusOne),
                Comma, Sp, Call("u", Seq(i, Plus, D(1))), Eq, Call("v", i), Dot),
        ]));
    }

    private static Formula PowerSum(Formula n, Formula exponent) =>
        Seq(new Formula.Subscript(Sum, Seq(D(0), Sp, Leq, Sp, R, Sp, Lt, Sp, n)),
            Sp, new Formula.Power(R, exponent));

    private static Formula CountFormula() => Disp(new Formula.Aligned([
        Seq(Parameters(Q, Dim, A), D(2), Sp, Leq, Sp, Dim, Sp, Land, Sp, A, Sp, Leq, Sp, Q,
            Sp, Implies),
        Seq(Paren(DimMinusOne), PowerSum(Q, Dim), Plus, Paren(Seq(Q, Minus, A)),
            PowerSum(A, DimMinusOne), Sp, Leq, Sp, Call("card", Edges), Dot),
    ]));

    private static Formula FiniteDensityFormula() => Disp(new Formula.Aligned([
        Seq(Parameters(Q, Dim), D(0), Sp, Lt, Sp, Q, Sp, Land, Sp, D(2), Sp, Leq, Sp, Dim,
            Sp, Implies),
        Seq(LowerBound, Minus, new Formula.Fraction(Seq(Dim, Plus, D(1)), Q),
            Sp, Leq, Sp, Density, Dot),
    ]));

    private static Formula ResultFormula() => Disp(Seq(
        Parameters(Dim), D(3), Sp, Leq, Sp, Dim, Sp, Implies, Sp, LowerBound, Sp, Leq, Sp,
        new Formula.Subscript(Seq(Operatorname, Grp(F.Id("liminf"))), Seq(Q, To, Sp, Infty)),
        Sp, Density, Dot));
}
