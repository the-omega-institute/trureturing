using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.PeriodicOrbits;

internal sealed class AsgarliGhiocaCommonTargetRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/asgarlighioca2026collision");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A degree-twelve polynomial in characteristic two has no common-target parameter.",
        H("Asgarli–Ghioca Question 9.9"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("asgarli-ghioca-common-target-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The universal common-target claim"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("claim")), Iff, Sp, ClaimProposition()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 9.9, equation (9.4.3), quantifies over every prime p. "
                        + "The coefficients of g, all three marked points and the parameter "
                        + "belong to Kₚ, the algebraic closure of the prime field. The degree "
                        + "is at least two and evaluation of g fails additivity for some x and y in Kₚ.")),
                    Paragraph(Text(
                        "Write gλ(z) = g(z) + λ. The superscripts m and n denote compositional iterates "
                        + "at two independently chosen positive times, as in §1.1. Lean expresses "
                        + "positivity by 0 < m and 0 < n and infinitude by Set.Infinite."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("asgarli-ghioca-common-target-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("An empty common-target parameter set"),
                StatementSource.FromAuthor(Disp(new Formula.Not(ClaimProposition()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Over the algebraic closure of the field with two elements, put A(z) = z⁴ + z "
                        + "and g(z) = z + A(z)³. Its degree is twelve. Choose ω with ω² + ω + 1 = 0 "
                        + "and t with A(t) = 1. Then A(ωt) = ω and A(t + ωt) = ω + 1. "
                        + "Each of 1, ω and ω + 1 cubes to 1. Consequently g(t + ωt) = t + ωt + 1 "
                        + "and g(t) + g(ωt) = t + ωt, so g is nonadditive.")),
                    Paragraph(Text(
                        "Fourth powers are additive in characteristic two. For each c in the "
                        + "four-element subfield, c⁴ = c, so A(z + c) = A(z). Every iterate of "
                        + "gλ commutes with translation by c, for every parameter λ.")),
                    Paragraph(Text(
                        "If gλ iterated m times sends 0 to ω and gλ iterated n times sends 1 to ω, "
                        + "translation by 1 converts the second hit to a hit of ω + 1 from 0. "
                        + "Translation by ω makes 2m a positive return time of 0. Let D be its least "
                        + "positive period. If a nonzero translation c is hit at index r modulo D, "
                        + "then 0 < r < D and the complementary index D − r also hits c, since "
                        + "the iterate at D − r sends c to 0 and commutes with translation by c. "
                        + "Distinct indices below D give distinct points. Thus r = D − r, so both "
                        + "distinct targets would have to occur at the unique halfway position.")),
                    Paragraph(Text(
                        "The contradiction gives an empty parameter set for the marked triple "
                        + "(0, 1, ω) over the entire algebraic closure, for all positive m and n. "
                        + "For this polynomial, Question 9.10 therefore has minimum s = 2, "
                        + "the smallest value allowed by that question."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("asgarli-ghioca-2026-common-target"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula ClaimProposition()
    {
        var p = F.Id("p");
        var g = F.Id("g");
        var x = F.Id("x");
        var y = F.Id("y");
        var field = Seq(F.Id("K"), Underscore, Grp(p));
        var first = Seq(Alpha, Underscore, Grp(D(1)));
        var second = Seq(Alpha, Underscore, Grp(D(2)));
        var iterate = Seq(g, Underscore, Grp(LambdaLower));
        var additive = Seq(Forall, Sp, x, Comma, y, InMacro, Sp, field, Comma, Sp,
            g, Parenthesized(Seq(x, Plus, y)), Eq, g, Parenthesized(x), Plus, g, Parenthesized(y));
        var parameters = Seq(
            OpenBrace, LambdaLower, InMacro, Sp, field, Mid, Sp,
            Exists, Sp, F.Id("m"), Comma, F.Id("n"), InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Underscore, Grp(Gt, D(0)), Comma, Sp,
            iterate, Caret, Grp(F.Id("m")), Parenthesized(first), Eq,
            iterate, Caret, Grp(F.Id("n")), Parenthesized(second), Eq, Beta, CloseBrace);
        return Parenthesized(Seq(
            Forall, Sp, p, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            Operatorname, Grp(F.Id("Prime")), Parenthesized(p), Implies, Sp,
            Forall, Sp, g, InMacro, Sp, field, OpenBracket, F.Id("z"), CloseBracket, Comma, Sp,
            Operatorname, Grp(F.Id("deg")), Parenthesized(g), Geq, D(2), Land, Sp,
            new Formula.Not(Parenthesized(additive)), Implies, Sp,
            Forall, Sp, first, Comma, second, Comma, Beta, InMacro, Sp, field, Comma, Sp,
            Operatorname, Grp(F.Id("Infinite")), Parenthesized(parameters)));
    }

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
