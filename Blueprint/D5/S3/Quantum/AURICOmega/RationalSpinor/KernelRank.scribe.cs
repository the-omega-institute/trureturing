using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class KernelRankDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank";

    public DocumentDefinition Create()
    {
        Formula m = F.Id("m");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The signed fidelity of rational unit quaternions has rational rank five, and the squared normalized dot product of rational rays of integer quaternions has rational rank ten.",
            H("The rational ranks of the signed and of the projective fidelity"),
            Blocks(
                Paragraph(Text("Factors(K, m) says that there are rational functions f and g with K(p, q) equal to the sum of f(p, k) g(q, k) over all k below m, for all points p and q. The least such m is the rank of K over the rational numbers.")),
                Paragraph(Text("The signed fidelity of two rational unit quaternions is signed(p, q) = (1 + p·q)/2. The projective fidelity of two nonzero integer quaternions is projective(a, b) = (a·b)²/(|a|² |b|²). The dot is the Euclidean dot product of the four coordinates.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("signed-fidelity-rank", "signed_fidelity_rank_five", "The signed fidelity has rank five",
                    All("N", ["m"], Same(C("Factors", F.Id("signed"), m), Le(D(5), m))),
                    "The points are all rational unit quaternions. On a subset of them the rank can be smaller.",
                    "This is Omega.KernelRank.signed_factorsThrough_iff."),
                Law("projective-fidelity-rank", "projective_fidelity_rank_ten", "The projective fidelity has rank ten",
                    All("N", ["m"], Same(C("Factors", F.Id("projective"), m), Le(D(1, 0), m))),
                    "The points are all nonzero integer quaternions, and quaternions on one rational ray have the same fidelities.",
                    "This is Omega.KernelRank.projective_factorsThrough_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
