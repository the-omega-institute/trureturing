using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSmallShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for four or five shifts in a ternary vector space.",
        H("Johnson–Ravi's four- and five-shift maxima"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-small-shift-maximum"),
                DeclarationHandle.Create(Module + ".result"),
                H("The greatest attainable triple count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least three, s equal to four or five, and natural t < 3^n, the theorem gives the greatest element of the set of "
                        + "literal ordered triple counts obtained from subsets A and B of F_3^n with "
                        + "cardinalities s and t. CountTriples counts ordered triples (a,b,b') in A times B times B with a+b=b'.")),
                    Paragraph(DefinitionDsl.Text(
                        "Write r for t modulo nine. The greatest attainable count is "
                        + "s(t-r)+r^2 less the product of 9-s and the maximum of 0, r-3 and 2r-9. "
                        + "The IsGreatest assertion includes both an attaining pair of sets and "
                        + "the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "For fixed B, the shift score c(a) is the cardinality of B intersected with B-a. "
                        + "The zero shift is largest and opposite shifts have equal score. Thus a maximizing "
                        + "four-shift set uses 0,u,-u,v, while a maximizing five-shift set also uses -v. "
                        + "The two directions preserve the affine cosets of their nine-point span.")),
                    Paragraph(DefinitionDsl.Text(
                        "The finite nine-point calculation assigns each occupancy m its exact deficit D_s(m). "
                        + "The two-direction line counts give the rows D_4 and D_5, complementation gives "
                        + "symmetry, and residue subadditivity combines cosets. The resulting upper bound is "
                        + "attained by filling complete cosets and one extremal partial coset. Proposition 5.1 "
                        + "and Remarks 5.4–5.5 supply the earlier lower construction and established residue "
                        + "cases. The plane bound gives exact values at residues two, four, five and seven for both sizes beyond the small and complementary endpoints."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("johnson-ravi-problem-7-1-small-shift-maximum"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.result_six"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum.result_seven"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.result_eight"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.result_nine"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten_all"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.result_eleven"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum.result_twelve"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum.result_thirteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum.result_fourteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum.result_fifteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.result_sixteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentytwo"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.problem_7_1_24_to_27"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26"),
                     DeclarationHandle.Create("D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1")])),
            Paragraph(DefinitionDsl.Text(
                "The signed endpoints at residue distances sixteen through twenty-six modulo 81 give the published "
                + "maximum for 28≤s≤81, s<3^n/3 and t<3^n. This range requires n≥5 and, at s=81, n≥6. The residue conditions imply t≥16. At distances twenty through twenty-five, the attained formula also holds for 27≤s≤81 and s,t≤3^n. At distance twenty-seven the signed result covers s=29 and s=30 whenever t<3^n.")),
            Shared("johnson-ravi-assemble-product-fibers", "assembleProductFibers",
                "Assembling prescribed fibers", AssemblyFormula(),
                "Let M, P and C be additive commutative groups, with M finite and equality on P "
                + "decidable. For an additive equivalence e from M to P × C and any family S of "
                + "finite subsets of P indexed by C, the displayed subset of M is the assembly.",
                DescribeRole.Definition),
            Shared("johnson-ravi-recover-product-fiber", "productFiber_assembleProductFibers",
                "Recovering a prescribed fiber", RecoveryFormula(),
                "Let M, P and C be additive commutative groups with M and P finite and equality on "
                + "P decidable. For every additive equivalence e from M to P × C, every family S "
                + "of finite subsets of P indexed by C and every c in C, the pulled-back fiber "
                + "of the assembly at c equals S(c)."),
            Shared("johnson-ravi-sum-full-partial-fibers", "sum_full_and_partial_fibers",
                "Summing scores over full and residual fibers", FullPartialFormula(),
                "Let X and Y be finite types with equality on Y decidable, T a finite subset of Y, "
                + "z an element of Y outside T, and R a finite subset of X. For every "
                + "natural-valued score w on finite subsets of X with w(empty) = 0, let S(c) be "
                + "all of X for c in T, R for c = z, and empty otherwise. The sum ranges over Y."),
            Shared("johnson-ravi-lift-product-shift", "liftProductShift",
                "Lifting a shift with zero complementary coordinate", LiftFormula(),
                "Let M, P and C be additive commutative groups and e an additive equivalence "
                + "from M to P × C. The rule sends each d in P to an element of M and defines "
                + "an embedding of P into M.",
                DescribeRole.Definition),
            Shared("johnson-ravi-lift-product-triples", "shiftTripleCount_liftProductShift",
                "Summing lifted shift-triple counts", LiftedCountFormula(),
                "Let M, P and C be additive commutative groups with P and C finite and equality "
                + "on M and P decidable. For every additive equivalence e from M to P × C and "
                + "finite subsets D of P and B of M, map D into M by liftProductShift. The "
                + "ordered triple count then sums over all c in C, using the pullback of B "
                + "along p ↦ e⁻¹(p,c) in each summand."))));

    private static DocumentBlock Shared(
        string id, string declaration, string title, Formula formula, string scope,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(scope))),
            role);

    private static Formula AssemblyFormula()
    {
        Formula x = F.Id("x"), e = F.Id("e"), s = F.Id("S");
        Formula coordinates = Seq(e, Open, x, Close);
        Formula first = new Formula.Subscript(Grp(coordinates), D(1));
        Formula second = new Formula.Subscript(Grp(coordinates), D(2));
        return Seq(Call("assembleProductFibers", e, s), Sp, Eq, Sp,
            OpenBrace, x, Sp, InMacro, Sp, F.Id("M"), Sp, Mid, Sp,
            first, Sp, InMacro, Sp, Seq(s, Open, second, Close), CloseBrace);
    }

    private static Formula RecoveryFormula()
    {
        Formula e = F.Id("e"), s = F.Id("S"), c = F.Id("c");
        return Seq(Call("productFiber", e, Call("assembleProductFibers", e, s), c),
            Sp, Eq, Sp, s, Open, c, Close);
    }

    private static Formula FullPartialFormula()
    {
        Formula c = F.Id("c"), t = F.Id("T"), x = F.Id("X");
        Formula w = F.Id("w"), r = F.Id("R"), s = F.Id("S");
        Formula sum = new Formula.Subscript(Sum, Grp(c, Sp, InMacro, Sp, F.Id("Y")));
        return Seq(sum, Sp, w, Open, s, Open, c, Close, Close, Sp, Eq, Sp,
            Call("card", t), Sp, Cdot, Sp, w, Open, x, Close, Sp, Plus, Sp, w, Open, r, Close);
    }

    private static Formula LiftFormula()
    {
        Formula e = F.Id("e"), d = F.Id("d");
        return Seq(Call("liftProductShift", e), Open, d, Close, Sp, Eq, Sp,
            e, Caret, Grp(Minus, D(1)), Open, d, Comma, D(0), Close);
    }

    private static Formula LiftedCountFormula()
    {
        Formula c = F.Id("c"), e = F.Id("e"), d = F.Id("D"), b = F.Id("B");
        Formula sum = new Formula.Subscript(Sum, Grp(c, Sp, InMacro, Sp, F.Id("C")));
        Formula shifts = Call("map", Call("liftProductShift", e), d);
        return Seq(Call("shiftTripleCount", shifts, b), Sp, Eq, Sp,
            sum, Sp, Call("shiftTripleCount", d, Call("productFiber", e, b, c)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), s = F.Id("s"), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, s, Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(
            OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula greatest = Call(
            "IsGreatest", values, Seq(
                s, Sp, Open, t, Sp, Minus, Sp, r, Close, Sp,
                Plus, Sp, r, Caret, D(2), Sp, Minus, Sp,
                Seq(Open, D(9), Sp, Minus, Sp, s, Close), Sp, Times, Sp,
                Max, Sp, Open, D(0), Comma, Sp, r, Sp, Minus, Sp,
                D(3), Comma, Sp, D(2), Sp, Times, Sp, r, Sp, Minus, Sp,
                D(9), Close));
        Formula sizeScope = Seq(t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(9)));
        Formula scope = Seq(D(3), Sp, Leq, Sp, n, Sp, Land, Sp,
            D(4), Sp, Leq, Sp, s, Sp, Land, Sp, s, Sp, Leq, Sp, D(5), Sp, Land, Sp, sizeScope);
        Formula conclusion = Seq(Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, s, Colon, Sp, Nat, Comma, Sp, conclusion);
    }
}
