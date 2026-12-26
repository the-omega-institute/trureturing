using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.GuardedRules;

internal sealed class ComputedFunctionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/GuardedRules/ComputedFunctions.";
    private static readonly LibraryNoteRef ReactionNetworks =
        LibraryNoteRef.Create("D5/L/Computability/chendotysoloveichik2014deterministic");

    private static readonly Formula
        C = F.Id("C"), I = F.Id("I"), J = F.Id("J"), M = F.Id("M"),
        S = F.Id("S"), b = F.Id("b"), c = F.Id("c"), f = F.Id("f"),
        g = F.Id("g"), i = F.Id("i"), j = F.Id("j"), k = F.Id("k"),
        m = F.Id("m"), n = F.Id("n"), o = F.Id("o"), p = F.Id("p"),
        r = F.Id("r"), t = F.Id("t"), w = F.Id("w"), x = F.Id("x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Programs of commuting reduced rules compute exactly the sums of capped minima of quotients over disjoint inputs, plus at most one further input, and two kinds of remainder.",
        H("Functions Computed by Commuting Rules"),
        Blocks(
            Paragraph(Text("A finite list of guarded rules can compute a function. Put the arguments x_1, ..., x_p "
                + "into p input registers and fixed constants into all others, let the rules fire until "
                + "nothing is enabled, and read the output register. The program computes f when every "
                + "schedule halts and leaves f(x) there, whatever order the schedule chooses. Reaction "
                + "networks whose output settles at f(x) for every order of the reactions compute exactly "
                + "the functions with a semilinear graph, by a theorem of Chen, Doty and Soloveichik. If "
                + "the rules are reduced and commute pairwise, much less remains, and all of it can be "
                + "written down.")),
            Paragraph(Text("A state is a vector of natural numbers with one entry for each register in I and "
                + "finitely many nonzero entries; N^(I) is the set of all states. For a rule r, the vectors "
                + "d_r and a_r are what a firing removes and adds, the displacement delta_r = a_r - d_r is "
                + "an integer vector, and T_r is the map on states that fires r when it may fire and "
                + "changes nothing otherwise. The rule is reduced when no register occurs in both a_r and "
                + "d_r.")),
            Paragraph(Text("A word is a finite list of rule names, |w|_j counts the letter j in the word w, and "
                + "run(r, w, s) is the state after applying the maps of its letters to s in order. The word "
                + "is a maximal firing sequence from s when each letter is enabled at its turn and no rule "
                + "is enabled at the end, and an infinite sequence of names is an infinite firing when all "
                + "its finite beginnings can be fired.")),
            Definition("counter-program", "Program", "Programs",
                Rows(Seq(Given(Typed(N, p)), SemiSpace, Fn("Program", p), Eq),
                    Indent(OpenBrace, Components, Sp, Mid, Sp,
                        I, Comma, J, Say("are", "finite"), Comma),
                    Indent(Indent(r, Colon, Sp, J, Sp, To, Sp, Rule(I), Comma, SemiSpace,
                        Input, Colon, Sp, Fn("Fin", p), Sp, To, Sp, I, Say("is", "injective"), Comma, SemiSpace,
                        Constants, Colon, Sp, I, Sp, To, Sp, N, Comma, SemiSpace, Output, Sp, InMacro, Sp, I, CloseBrace))),
                Paragraph(Text("I is the set of registers, J names the rules r_j, the map in lists the input registers, "
                + "e holds the constants, and out is the output register, which may be one of the inputs. "
                + "The constants of input registers are not used.")),
                Paragraph(Text("In the initial state the input registers hold the arguments, and all others hold their "
                + "constants.")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Given(Typed(N, p), Typed(Fn("Program", p), Parts), Typed(Inputs, x))),
                    Indent(Paren(All(k, Fn("Fin", p), Seq(At(Start, At(Input, k)), Eq, At(x, k)))), Sp, Land, Sp,
                        Paren(All(i, Seq(I, Sp, Setminus, Sp, Fn("range", Input)), Seq(At(Start, i), Eq, At(Constants, i))))))),
                Paragraph(Text("The program computes f when no schedule runs for ever and every maximal firing sequence "
                + "leaves f(x) in the output register.")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Given(Typed(N, p), Typed(Fn("Program", p), Parts), Typed(Paren(Seq(Inputs, Sp, To, Sp, N)), f)), SemiSpace, Computes, Sp, Leftrightarrow, Sp,
                        Forall, Sp, x, Sp, InMacro, Sp, Inputs, Comma),
                    Indent(Not(Paren(Some(SigmaLower, Paren(Seq(N, Sp, To, Sp, J)), Fn("IsInfiniteFiring", r, Start, SigmaLower)))), Sp, Land),
                    Indent(Paren(All(w, Fn("List", J), Seq(Fn("IsMaximalWord", r, Start, w), Sp, Rightarrow, Sp,
                        At(Fn("run", r, w, Start), Output), Eq, At(f, x))))))),
                Paragraph(Text("The program is commuting when its rules are reduced, have nonzero guards, are pairwise "
                + "different and commute pairwise.")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Given(Typed(N, p), Typed(Fn("Program", p), Parts)), SemiSpace, Commuting, Sp, Leftrightarrow),
                    Indent(Paren(All(j, J, Fn("Reduced", Sub(r, j)))), Sp, Land, Sp,
                        Paren(All(j, J, Seq(Den(Sub(r, j)), Neq, Sp, D(0)))), Sp, Land, Sp, Fn("Injective", r)),
                    Indent(Land, Sp, Paren(AllCommute(J)))))),
            Definition("capped-minimum", "floorMin", "A capped minimum of quotients",
                Rows(
                    Seq(Given(Typed(N, p), Typed(NInf, C), Typed(Subsets, S), Typed(Inputs, m, x))),
                    Indent(Open, Paren(Seq(C, Lt, Infty, Sp, Lor, Sp, S, Neq, Sp, Emptyset)), Sp, Rightarrow),
                    Indent(Indent(CappedMin(C, S), Eq,
                        Minimum(C, Over(Min, Seq(i, Sp, InMacro, Sp, S), Floor(At(x, i), At(m, i)))), Close)),
                    Indent(Land, Sp, Open, C, Eq, Infty, Sp, Land, Sp, S, Eq, Emptyset, Sp, Rightarrow, Sp,
                        CappedMin(C, S), Eq, D(0), Close)),
                Paragraph(Text("The minimum over an empty set is infinite, so with S empty the value is C. If C is "
                + "infinite as well, the value is set to zero. Quotients are rounded down, and a quotient "
                + "by zero reads as zero."))),
            Definition("floor-sums", "IsFloorSum", "Sums of capped minima",
                Rows(
                    Seq(Given(Typed(N, p), Typed(Paren(Seq(Inputs, Sp, To, Sp, N)), f)), SemiSpace, Fn("IsFloorSum", f), Sp, Leftrightarrow),
                    Indent(Exists, Sp, Typed(N, n), SemiSpace, Typed(Seq(Fn("Fin", n), Sp, To, Sp, Subsets), S), SemiSpace,
                        Typed(Seq(Fn("Fin", n), Sp, To, Sp, N), b), SemiSpace, Typed(Inputs, m), SemiSpace,
                        Typed(Seq(Fn("Fin", n), Sp, To, Sp, NInf), C), SemiSpace, Typed(Seq(Inputs, Sp, To, Sp, N), g), Comma),
                    Indent(Paren(All(j, Fn("Fin", n), Seq(Sub(S, j), Neq, Sp, Emptyset))), Sp, Land, Sp,
                        Paren(Seq(Forall, Sp, j, Comma, Sp, t, Sp, InMacro, Sp, Fn("Fin", n), Comma, SemiSpace, j, Neq, Sp, t, Sp,
                            Rightarrow, Sp, Fn("Disjoint", Sub(S, j), Sub(S, t))))),
                    Indent(Land, Sp, Paren(All(j, Fn("Fin", n), Seq(D(1), Leq, Sp, At(b, j)))), Sp, Land, Sp,
                        Paren(All(i, Fn("Fin", p), Seq(D(1), Leq, Sp, At(m, i))))),
                    Indent(Land, Sp, Open, Paren(Some(c, N, All(x, Inputs, Seq(At(g, x), Eq, c)))), Sp, Lor),
                    Indent(Indent(Paren(Some(o, Fn("Fin", p), Some(c, N, Seq(Paren(All(j, Fn("Fin", n), Not(Paren(Seq(o, Sp, InMacro, Sp, Sub(S, j)))))), Sp,
                        Land, Sp, All(x, Inputs, Seq(At(g, x), Eq, At(x, o), Plus, c)))))), Close)),
                    Indent(Land, Sp, All(x, Inputs, Seq(At(f, x), Eq, At(g, x), Plus,
                        Over(Sum, Seq(j, Sp, InMacro, Sp, Fn("Fin", n)), Seq(At(b, j), Sp, Cdot, Sp, CappedMin(Sub(C, j), Sub(S, j)))))))),
                Paragraph(Text("An example is min(x_1, x_2) + 3 min(5, x_3 / 2) + x_4 + 7 with the quotient rounded "
                + "down. No input may occur twice."))),
            Definition("input-remainders", "IsInputRemainder", "An input minus a multiple of a capped minimum",
                Rows(
                    Seq(Given(Typed(N, p), Typed(Paren(Seq(Inputs, Sp, To, Sp, N)), f)), SemiSpace, Fn("IsInputRemainder", f), Sp, Leftrightarrow),
                    Indent(Exists, Sp, Typed(Fn("Fin", p), o), SemiSpace, Typed(N, M), SemiSpace, Typed(NInf, C), SemiSpace,
                        Typed(Subsets, S), SemiSpace, Typed(Inputs, m), Comma),
                    Indent(D(1), Leq, Sp, M, Sp, Land, Sp, Paren(All(i, Fn("Fin", p), Seq(D(1), Leq, Sp, At(m, i)))), Sp, Land, Sp,
                        Not(Paren(Seq(o, Sp, InMacro, Sp, S)))),
                    Indent(Land, Sp, All(x, Inputs, Seq(InZ(At(f, x)), Eq, At(x, o), Minus, M, Sp, Cdot, Sp,
                        CappedMin(Minimum(Floor(At(x, o), M), C), S))))),
                Paragraph(Text("With S empty and C infinite this is the remainder of x_o on division by M. The set S may "
                + "be empty."))),
            Definition("constant-remainders", "IsConstantRemainder", "A constant minus a multiple of a capped minimum",
                Rows(
                    Seq(Given(Typed(N, p), Typed(Paren(Seq(Inputs, Sp, To, Sp, N)), f)), SemiSpace, Fn("IsConstantRemainder", f), Sp, Leftrightarrow),
                    Indent(Exists, Sp, Typed(N, c, M, C), SemiSpace, Typed(Subsets, S), SemiSpace, Typed(Inputs, m), Comma),
                    Indent(D(1), Leq, Sp, M, Sp, Land, Sp, Paren(All(i, Fn("Fin", p), Seq(D(1), Leq, Sp, At(m, i)))), Sp, Land, Sp,
                        M, Sp, Cdot, Sp, C, Leq, Sp, c),
                    Indent(Land, Sp, All(x, Inputs, Seq(InZ(At(f, x)), Eq, c, Minus, M, Sp, Cdot, Sp, CappedMin(C, S))))),
                Paragraph(Text("An example is 10 - 3 min(3, x_1), a function that decreases to a positive value."))),
            Theorem("functions-of-commuting-programs", "computed_by_commuting_iff", "The functions computed by commuting programs",
                Rows(
                    Seq(Given(Typed(N, p), Typed(Paren(Seq(Inputs, Sp, To, Sp, N)), f))),
                    Indent(Open, Paren(ByCommuting), Sp, Leftrightarrow, Sp, Fn("IsFloorSum", f), Sp, Lor, Sp,
                        Fn("IsInputRemainder", f), Sp, Lor, Sp, Fn("IsConstantRemainder", f), Close),
                    Indent(Land, Sp, Open, Paren(ByCommuting), Sp, Rightarrow, Sp, Exists, Sp, c, Comma, Sp, b, Sp, InMacro, Sp, N, Comma,
                        SemiSpace, Forall, Sp, x, Sp, InMacro, Sp, Inputs, Comma),
                    Indent(Indent(At(f, x), Leq, Sp, c, Plus, b, Sp, Cdot, Sp,
                        Over(Sum, Seq(i, Sp, InMacro, Sp, Fn("Fin", p)), At(x, i)), Close))), AssessedProvenance.FromRepo(ReactionNetworks),
                "A function is computed by a commuting program exactly when it has one of the three "
                + "forms. In particular it grows at most linearly. The function min(1, x_1) + min(2, x_1), "
                + "in which one input feeds two minima, is not among them. Its values at 0, 1, 2 and 3 are "
                + "0, 2, 3 and 3. A sum of the first form that is bounded and vanishes at zero is a multiple "
                + "of min(C, x_1 / m) with the quotient rounded down, which cannot rise by two and then by "
                + "one, and the two kinds of remainder are at most x_1 or never above their value at zero.",
                "In a commuting family each register belongs to the guard of at most one rule, and no "
                + "rule refills a guard. If the output register is in no guard, it only receives: each rule "
                + "adds a multiple of its firing count, which is a minimum of quotients of inputs with a "
                + "cap coming from the constant registers. This is the first form. If the output register "
                + "is in the guard of some rule, no rule adds to it and only that rule takes from it. The "
                + "other two forms describe the remainder, according to whether the output is an input "
                + "register or a constant one.",
                "Conversely, a sum is computed by one rule for each minimum and one more rule for the "
                + "added constant, with extra registers that hold the caps, and each remainder is computed "
                + "by a single rule.",
                "Commuting programs have reduced rules by definition, and this matters. The single rule "
                + "that requires one unit of X and one of C and returns C and a unit of the output is not "
                + "reduced. With inputs x_1 in X and x_2 in C it computes x_1 when x_2 is positive and 0 "
                + "otherwise, which has none of the three forms. The conditions on zero guards and on "
                + "repeated rules cost nothing: a program with a zero guard never halts, and a repeated "
                + "rule can be removed without changing the computed function. These examples and remarks "
                + "were checked by hand and are not compiled in Lean.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/Commutation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/FiringSequences")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S0/Computability/GuardedRules/ReducedSchedules")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula P => F.Id("P");

    private static Formula Inputs => new Formula.Power(N, p);

    private static Formula Subsets => Fn("Finset", Fn("Fin", p));

    private static Formula Components =>
        Seq(Open, I, Comma, Sp, J, Comma, Sp, r, Comma, Sp, Op("in"), Comma, Sp, F.Id("e"), Comma, Sp, Op("out"), Close);

    private static Formula Parts => Seq(P, Eq, Components);

    private static Formula Start => Fn("start", P, x);

    private static Formula Computes => Fn("Computes", P, f);

    private static Formula Commuting => Fn("Commuting", P);

    private static Formula CappedMin(Formula cap, Formula inputs) => Fn("floorMin", cap, inputs, m, x);

    private static Formula ByCommuting => Some(P, Fn("Program", p), Seq(Commuting, Sp, Land, Sp, Computes));

    private static Formula Input => Op("in");

    private static Formula Constants => F.Id("e");

    private static Formula Output => Op("out");

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula NInf => Join(Cup, N, Seq(OpenBrace, Infty, CloseBrace));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Rule(Formula registers) => Fn("Rule", registers);

    private static Formula Den(Formula rule) => Sub(F.Id("d"), rule);

    private static Formula Map(Formula rule) => Sub(F.Id("T"), rule);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula Join(Formula connective, params Formula[] parts) =>
        parts.Aggregate((left, right) => Seq(left, Sp, connective, Sp, right));

    private static Formula All(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Some(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, variable, Sp, InMacro, Sp, domain, Comma, SemiSpace, body);

    private static Formula Typed(Formula type, params Formula[] variables) =>
        Seq(Open, variables.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Colon, Sp, type, Close);

    private static Formula Given(params Formula[] binders) => Seq(Forall, Sp, Seq(binders), Comma);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) })]));

    private static Formula Not(Formula value) => Seq(Neg, Sp, value);

    private static Formula Over(Formula op, Formula range, Formula body) =>
        Seq(op, Underscore, Grp(range), Sp, body);

    private static Formula Floor(Formula top, Formula bottom) =>
        Seq(Lfloor, Sp, new Formula.Fraction(top, bottom), Sp, Rfloor);

    private static Formula InZ(Formula value) => Seq(Open, value, Colon, Sp, Z, Close);

    private static Formula Minimum(params Formula[] values) => new Formula.Apply(Min, [.. values]);

    private static Formula Commutes(Formula left, Formula right) =>
        Seq(Map(left), Sp, Circ, Sp, Map(right), Eq, Map(right), Sp, Circ, Sp, Map(left));

    private static Formula AllCommute(Formula names) => Seq(
        Forall, Sp, F.Id("j"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, names, Comma, SemiSpace,
        F.Id("j"), Neq, Sp, F.Id("t"), Sp, Rightarrow, Sp,
        Commutes(Sub(F.Id("r"), F.Id("j")), Sub(F.Id("r"), F.Id("t"))));
}
