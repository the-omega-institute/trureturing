using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class RiveraSignedPermutationRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots";
    private static readonly LibraryNoteRef Rivera =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/rivera2026parity");
    private static readonly LibraryNoteRef Dwork =
        LibraryNoteRef.Create("D5/L/RecurrenceComposition/krattenthalermuller2014truncateddwork");

    private static Formula K => F.Id("k");
    private static Formula C => F.Id("c");
    private static Formula P => F.Id("sigma");
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Divisibility forced by a vanishing signed sum of permutation roots.",
        H("Rivera's Conjecture 1.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rivera-signed-roots"), DeclarationHandle.Create(Module + ".signedRoots"),
                H("Signed sum of permutation roots"), StatementSource.FromAuthor(Disp(SignedSum())),
                AssessedProvenance.FromLiterature(Rivera),
                Blocks(Paragraph(Text("The permutations act on Fin c. Each permutation whose kth power "
                    + "is the identity contributes its integer sign once."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rivera-conjecture-1-4"), DeclarationHandle.Create(Module + ".result"),
                H("Divisibility when the signed sum vanishes"), StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(Rivera, Dwork),
                Blocks(
                    Paragraph(Text("The signed cycle index expresses the exponential coefficient in degree c "
                        + "as the signed sum divided by c factorial. In the coefficient calculation, partitions "
                        + "include the fixed points. The cycle-type cardinality formula supplies the factorial "
                        + "and powers of cycle lengths that occur in the denominator.")),
                    Paragraph(Text("Fix a prime p and put h equal to p raised to one more than the p-adic "
                        + "valuation of k. Replace the test that a cycle length divides k by the same test on "
                        + "its prime-to-p part. The resulting exponential has coefficients with denominators "
                        + "coprime to p by the local Dieudonne-Dwork criterion. The difference of the two "
                        + "logarithms is supported in degrees divisible by h.")),
                    Paragraph(Text("For residue r equal to zero or one, multiply the original exponential "
                        + "coefficient in degree hq+r by h to the q times q factorial. Its reduction modulo p "
                        + "is the qth power of the sign of the linear term of the rescaled correction, and is "
                        + "nonzero. Hence a zero coefficient implies that neither c nor c-1 is divisible by h. "
                        + "Applying this at each prime and using the coprimality of c and c-1 gives the result."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rivera-2026-parity-permutation-roots-conjecture-1-4"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Roots() => Call("signedRoots", K, C);
    private static Formula Parameters(Formula value) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create("k"), Naturals, new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("c"), Naturals, value));
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula SignedSum() => Parameters(Seq(
        Roots(), Sp, Eq, Sp,
        new Formula.Subscript(Sum, Seq(P, Sp, InMacro, Sp, Call("Perm", Call("Fin", C)),
            Comma, Sp, new Formula.Power(P, K), Sp, Eq, Sp, D(1))),
        Sp, Call("sign", P)));
    private static Formula Result() => Parameters(Imp(Seq(D(0), Sp, Lt, Sp, K),
        Imp(Call("Even", K), Imp(Seq(D(2), Sp, Le, Sp, C), Imp(Seq(Roots(), Sp, Eq, Sp, D(0)),
            new Formula.Relation(Seq(C, Sp, Cdot, Sp, Open, C, Sp, Minus, Sp, D(1), Close),
                FormulaRelationOperator.Divides, K))))));
}
