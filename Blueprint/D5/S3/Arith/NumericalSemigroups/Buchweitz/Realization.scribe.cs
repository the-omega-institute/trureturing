using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Buchweitz;

internal sealed class BuchweitzRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization";
    private const string Question =
        "In sharp contrast with the above questions, let T ⊂ 2 + N be any finite subset. Does there exist a finite subset A ⊂ N, or more specifically a gapset, such that B(A) = T?";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/eliahou2023buchweitz");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite Buchweitz set of indices at least two is realized at depth two with unbounded conductor.",
        H("Universal realization of Buchweitz sets"),
        Blocks(
            Paragraph(Text("Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio, Question 4.3. “" +
                Question + "” [Original question, p. 12](https://arxiv.org/pdf/2011.09187v2#page=12)")),
            Describe.Lean(DescribeId.Create("exists-gapset-with-buchweitz-set"),
                DeclarationHandle.Create(Module + ".exists_gapset_with_buchweitz_set"),
                H("Every finite target occurs with arbitrarily large conductor"),
                StatementSource.FromAuthor(RealizationStatement()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The number m is the least positive member of S, and c is the least natural number from which all numbers belong to S. The floor in the depth formula expresses natural division.")),
                    Paragraph(Text("Choose the cutoff N as the maximum of 2 and the natural supremum of the finite target, so the empty target is allowed. Inverse finite differences give the cap counts. The separated fringe realizes the square profile H. With cutoff L in the fringe construction, reflection gives the actual n-fold sumset cardinality H(n)+n(c−2)+1−L at every n ≥ 1. At those same orders the signed excess agrees with the signed profile, which is nonpositive for every n > N. This gives equality of the positive support and T over all indices from two onward.")),
                    Paragraph(Text("The finite complement makes S a numerical semigroup. The same G answers the finite-set part of Question 4.3. Unbounded least conductors give infinitely many distinct semigroups for each T."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("eliahou-et-al-buchweitz-universal-realization"), ResolutionKind.Proved))),
        edges: [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer"))
        ]));

    private static Formula RealizationStatement()
    {
        var nat = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var target = Id("T");
        var bound = Id("B");
        var semigroup = Id("S");
        var gaps = Id("G");
        var multiplicity = Id("m");
        var conductor = Id("c");
        var x = Id("x");
        var y = Id("y");

        var positiveMembers = SetOf(x, nat, And(Lt(Num(0), x), Member(x, semigroup)));
        var tailStarts = SetOf(x, nat, F.Seq(F.Forall, F.Sp, y, F.Sp,
            F.InMacro, F.Sp, nat, F.Comma, F.Sp, Le(x, y), F.Sp, F.Implies, F.Sp, Member(y, semigroup)));
        var depth = new Formula.Floor(new Formula.Fraction(Subtract(Add(conductor, multiplicity), Num(1)), multiplicity));

        var support = new Formula.Apply(F.Seq(F.Mathcal, F.Grp(F.Id("B"))), [gaps]);
        return F.Disp(new Formula.Aligned([
            F.Seq(F.Amp, F.Forall, F.Sp, target, F.Sp, F.Subseteq, F.Sp, SetOf(x, nat, Le(Num(2), x)),
                F.Sp, F.Open, F.Id("finite"), F.Close, F.Comma, F.Sp,
                F.Forall, F.Sp, bound, F.Sp, F.InMacro, F.Sp, nat, F.Comma),
            F.Seq(F.Amp, F.Exists, F.Sp, semigroup, F.Sp, F.InMacro, F.Sp, Call("AddSubmonoid", nat), F.Comma, F.Sp,
                F.Exists, F.Sp, gaps, F.Sp, F.InMacro, F.Sp, Call("Finset", nat), F.Comma, F.Sp,
                F.Exists, F.Sp, multiplicity, F.Comma, conductor, F.Sp, F.InMacro, F.Sp, nat, F.Comma),
            F.Seq(F.Amp, F.Quad, Equal(Call("set", gaps), F.Seq(nat, F.Setminus, Call("carrier", semigroup))),
                F.Sp, F.Land, F.Sp, Call("IsLeast", positiveMembers, multiplicity)),
            F.Seq(F.Amp, F.Quad, F.Land, F.Sp, Call("IsLeast", tailStarts, conductor),
                F.Sp, F.Land, F.Sp, Equal(depth, Num(2)), F.Sp, F.Land, F.Sp, Lt(bound, conductor),
                F.Sp, F.Land, F.Sp, Equal(support, target))
        ]));
    }

    private static Formula SetOf(Formula variable, Formula type, Formula predicate) =>
        F.Seq(F.OpenBrace, Member(variable, type), F.Sp, F.Mid, F.Sp, predicate, F.CloseBrace);
    private static Formula Member(Formula item, Formula collection) =>
        new Formula.Relation(item, FormulaRelationOperator.MemberOf, collection);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
}
