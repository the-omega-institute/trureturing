using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class SplittingModFiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula m = F.Id("A");
        Formula w = F.Id("w");
        Formula k = F.Id("k");
        Formula o = F.Id("O");
        Formula e = F.Id("I");
        return DocumentDefinition.Create(ScribeNode.Create(
            "An explicit ring homomorphism sends the integer quaternions onto the two by two matrices over the field with five elements, with the classes modulo five as fibres.",
            H("The splitting of the integer quaternions modulo five"),
            Blocks(
                Paragraph(Text("An integer quaternion w + xi + yj + zk has four integer coordinates. The matrix split(q) has the rows (w + 2x, y + 2z) and (2z - y, w - 2x), and its entries are residues modulo 5. The square of 2 is -1 modulo 5. The zero matrix is O, and the identity matrix is I.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quaternion-split-five-homomorphism", "splitting_ring_homomorphism", "The splitting is a ring homomorphism",
                    And(All(Vars(p, q), Eq(C("split", Add(p, q)), Add(C("split", p), C("split", q)))), All(Vars(p, q), Eq(C("split", Times(p, q)), Times(C("split", p), C("split", q)))), Eq(C("split", D(0)), o), Eq(C("split", D(1)), e)),
                    "The product on the left is the Hamilton product, and the product on the right is the matrix product. The integer matrices before reduction do not multiply exactly, and their defect is divisible by 5.",
                    "This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_add, quaternionSplit5_mul, quaternionSplit5_zero and quaternionSplit5_one."),
                Law("quaternion-split-five-fibres", "splitting_surjective_fibres", "The splitting is surjective with the classes modulo five as fibres",
                    And(All(m, Eq(C("split", C("preimage", m)), m)), All(Vars(p, q), Same(Eq(C("split", p), C("split", q)), Some(k, Eq(p, Add(q, Times(D(5), k)))))), All(q, Same(Eq(C("split", q), o), C("divisible", q)))),
                    "The quaternion preimage(A) is given by an explicit formula in the entries of A. The quaternion k is an integer quaternion, and divisible(q) says that all four coordinates of q are divisible by 5.",
                    "Together with the homomorphism laws, this makes the ring of integer quaternions modulo 5 isomorphic to the ring of two by two matrices over the field with five elements.",
                    "This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_preimage, quaternionSplit5_eq_iff and quaternionSplit5_eq_zero_iff."),
                Law("quaternion-split-five-invariants", "splitting_norm_trace_conjugate", "Norm, trace and conjugate",
                    All(q, And(Eq(C("det", C("split", q)), C("residue", C("norm", q))), Eq(C("trace", C("split", q)), C("residue", Times(D(2), C("scalar", q)))), Eq(C("split", C("conj", q)), C("adj", C("split", q))))),
                    "The squared norm of q is norm(q), its coordinate w is scalar(q), and residue(n) is the class of the integer n modulo 5. The matrix adj(A) is the adjugate of A.",
                    "This combines Omega.Hurwitz.FreeGroup.quaternionSplit5_det, quaternionSplit5_trace and quaternionSplit5_conj."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
