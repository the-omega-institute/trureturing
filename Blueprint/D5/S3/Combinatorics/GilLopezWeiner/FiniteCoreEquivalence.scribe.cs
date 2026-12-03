using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GilLopezWeiner;

internal sealed class FiniteCoreEquivalenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/gillopezweiner2024positional1324");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A marked-core bijection proves the signed binomial identity for positional 1324-avoidance.",
        H("Gil–Lopez–Weiner Conjecture 1(i)"),
        Blocks(
            Paragraph(Text(
                "For positive k, the coefficient of degree n in T(a,k) counts permutations of 1 through n "
                + "with no subsequence of relative order 1324, whose maximum is exactly k positions "
                + "to the right of a, and whose values below a are all to the right of the maximum. "
                + "At zero distance, T(a,0) has only the degree-a term, with coefficient the number "
                + "of 1324-avoiders of size a−1. In particular T(1,0) is X. "
                + "The series f counts primitives by size minus one, so X times f is T(1,1).")),
            Describe.Lean(
                DescribeId.Create("counted-words-finite-equivalence"),
                DeclarationHandle.Create(Prefix + "countedWordsEquivCoreAndUnmarked"),
                H("Bijection with a marked core and an unmarked tuple"),
                StatementSource.FromAuthor(Disp(FiniteEquivalence())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "countedWords(a,k,n) is the finite class at positive distance. At zero distance it contains "
                        + "the avoiders of length a that start with a when n equals a and is empty otherwise. "
                        + "CoreAndUnmarked(a,k,n) records the number j of marked slots, their j positions among k, "
                        + "the unmarked primitive tuple in slot order of total added length d, and the "
                        + "all-marked core of length n−d.")),
                    Paragraph(Text(
                        "Remove values below a and factor the skeleton into primitive permutations. "
                        + "Attach each removed value to the next old suffix letter on its right, or to "
                        + "the trailing word if none lies to its right. A factor with an attachment is marked. "
                        + "Old suffix values decrease between blocks and avoid 213. A 1324 with exactly one small letter would require an old 213 in the suffix. In a 1324 with two small "
                        + "letters, the increasing old pair lies in a marked block. With three small letters, "
                        + "the last small letter has an old successor precisely when it is nontrailing. "
                        + "An occurrence using four small letters depends only on their relative order. "
                        + "Together these facts give invariance of avoidance under deleting or restoring "
                        + "unmarked factors and relabeling the old values. The empty primitive tuple "
                        + "leaves only the maximum and the trailing word."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("gil-lopez-weiner-conjecture-one-i"),
                DeclarationHandle.Create(Prefix + "gilLopezWeinerConjectureOne"),
                H("The signed binomial identity in every degree"),
                StatementSource.FromAuthor(Disp(Identity())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Taking cardinalities in the bijection gives the forward weighted binomial transform "
                    + "of the core series. A marked slot consumes at least one of the a−1 small values, "
                    + "so the core series vanishes at every index at least a. Inverting the forward "
                    + "transform with weight −f yields Conjecture 1(i) in the integer formal power series "
                    + "ring. The summand at j = k uses the prescribed T(a,0)."))),
                DescribeRole.Theorem)),
        []));

    private static Formula N() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), N(), body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static Formula FiniteEquivalence()
    {
        var a = F.Id("a");
        var k = F.Id("k");
        var n = F.Id("n");
        return All("a", All("k", All("n", Imp(Le(D(1), a),
            Call("Equiv", Call("countedWords", a, k, n), Call("CoreAndUnmarked", a, k, n))))));
    }

    private static Formula Identity()
    {
        var a = F.Id("a");
        var k = F.Id("k");
        var n = F.Id("n");
        var j = F.Id("j");
        var kMinusJ = new Formula.Binary(k, FormulaBinaryOperator.Subtract, j);
        var sign = new Formula.Power(Seq(Open, new Formula.Negate(D(1)), Close), j);
        var weight = new Formula.Power(F.Id("f"), j);
        var term = Mul(Mul(Mul(sign, Call("choose", k, j)), weight), Call("T", a, kMinusJ));
        var bound = new Formula.Binary(k, FormulaBinaryOperator.Add, D(1));
        var sum = Seq(F.Sum, Underscore, Grp(j, Sp, InMacro, Sp, Call("range", bound)), Sp,
            Open, term, Close);
        return All("a", All("k", Imp(Le(D(1), a), Imp(Le(a, k),
            All("n", Equal(Call("coeff", n, sum), D(0)))))));
    }
}
