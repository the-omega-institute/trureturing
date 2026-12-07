using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class CubicCoinvariantCardinalityDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula Paren(Formula a) => Seq(Open, a, Close);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula And(params Formula[] a) =>
        Seq([.. a.SelectMany((x, i) => i == 0 ? new[] { Paren(x) } : new[] { Sp, Land, Sp, Paren(x) })]);

    public DocumentDefinition Create()
    {
        var card = Call("card", V("Q"));
        var rank = Call("finrank", V("Z"), V("L"));
        var n = V("n");
        var statement = And(
            Eq(Pow(card, D(2)), Pow(D(3), rank)),
            Seq(V("I"), Sp, Neq, Sp, D(0)),
            Seq(Forall, Sp, Paren(Seq(n, Sp, Colon, Sp, V("N"))), Comma, Sp,
                new Formula.Logic(Paren(Eq(rank, Call("mul", D(2), n))),
                    FormulaLogicOperator.Implies, Eq(card, Pow(D(3), n)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "A cubic orbit sum determines the size of the actual integral coinvariant quotient.",
            H("Cardinality of the native cubic coinvariants"),
            Blocks(
                Paragraph(Text("Let L be a finite free integer module and g an integral linear equivalence "
                    + "such that x+g(x)+g(g(x))=0 for every x in L. Set D=1-g and Q=L/range(D), using "
                    + "the Coinvariants carrier from CubicHeisenbergPairing. Let I be the additive subgroup "
                    + "index of range(D). No bilinear form or perfectness assumption is needed for this count.")),
                Describe.Lean(DescribeId.Create("cubic-native-coinvariant-cardinality"),
                    DeclarationHandle.Create("D5/S3/QuadraticForms/CubicCoinvariantCardinality.cardinality"),
                    H("Square index and half-rank cardinality"),
                    StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("The cubic orbit sum gives D²x=-3g(x). If Dx=Dy, applying D and "
                            + "cancelling the nonzero integer -3 shows g(x)=g(y), hence x=y. Surjectivity of g "
                            + "identifies D(range(D)) exactly with 3L. The injective-map index formula makes "
                            + "its index I², while the finite free multiplication-by-three formula makes it "
                            + "3^rank. The additive subgroup quotient and the submodule quotient here have "
                            + "the same carrier, so I is exactly card(Q). This square is nonzero, and taking "
                            + "the unique natural square root in rank 2n gives card(Q)=3^n.")),
                        Paragraph(Text("At rank 24 the actual quotient has 3^12=531441 elements. These are "
                            + "the charge labels of the paired quotient when the hypotheses of the pairing "
                            + "theorem also hold. The 3^6=729 dimension of a corresponding irreducible finite "
                            + "Heisenberg representation is a separate representation-theoretic statement; "
                            + "this theorem proves the quotient count. For the positive primitive cube root "
                            + "zeta, the Bakalov–Kac commutator remains zeta to the negative of the native "
                            + "ternary pairing. The count is independent of that sign choice. A concrete "
                            + "Leech automorphism and the original charged sewing still require their own "
                            + "construction and verification."))), DescribeRole.Theorem))));
    }
}
