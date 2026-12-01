using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.PrimeForms.Crossing;

internal sealed class CrossingNormFormDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/PrimeForms/Crossing/CrossingNormForm.";
    private static Formula ForAll(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Id("Integers"), body);
    private static Formula Exists(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), Id("Integers"), body);
    private static DocumentBlock.Describe Result(string name, string id, string title, Formula statement,
        string discussion) => Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(statement), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(discussion))), DescribeRole.Theorem);

    public DocumentDefinition Create()
    {
        Formula t = Id("t"), p = Id("p"), q = Id("q"), x = Id("x"), y = Id("y"), n = Id("n");
        Formula crossing = Call("Qform", t, p, q), norm = Call("eisNorm", x, y);
        Formula range = new Formula.Logic(Exists("p", Exists("q", Equal(crossing,n))),
            FormulaLogicOperator.Iff, Exists("x", Exists("y", Equal(norm,n))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Every integral member of the crossing family has discriminant minus three and represents exactly the integers represented by the Eisenstein norm.",
            H("An integral shear of the Eisenstein norm"), Blocks(
                Paragraph(Text("For integers t,p,q, let Qₜ(p,q)=p²−(2t+1)pq+(t²+t+1)q² and let N(x,y)=x²+xy+y². The coordinate change x=p−(t+1)q, y=q is integral in both directions.")),
                Result("Qform_eq_eisNorm","norm","The shear preserves the value",
                    ForAll("t",ForAll("p",ForAll("q",Equal(crossing,Call("eisNorm",Call("shear",t,p,q),q))))),
                    "Substitute x=p−(t+1)q in x²+xq+q². The mixed coefficient is −2(t+1)+1=−(2t+1), and the q² coefficient is (t+1)²−(t+1)+1=t²+t+1. The formal proof uses the pinned integer polynomial certificate."),
                Result("Qform_discriminant","discriminant","The discriminant is always minus three",
                    ForAll("t",Equal(Call("formDiscriminant",Call("mixedMagnitude",t),Call("lastCoefficient",t)),new Formula.Negate(Num(3)))),
                    "For coefficients 1, −(2t+1), t²+t+1 the discriminant is (2t+1)²−4(t²+t+1). The terms depending on t cancel, leaving −3."),
                Result("Qform_range_eq_eisNorm","crossing-form-range-equals-eisenstein-norm","The same integers have representations",
                    ForAll("t",ForAll("n",range)),
                    "A witness (p,q) for Qₜ(p,q)=n gives (p−(t+1)q,q) for N=n. Conversely, from N(x,y)=n take p=x+(t+1)y and q=y. Applying the shear returns x and yields the required crossing representation. This gives both witness maps for every integer n. Equivalently, the ranges of the two integer-valued functions on pairs of integers are equal. The mixed Lean check proves this equivalence using the two directions of set membership. This equality supplies the norm-state interpretation of the crossing form. The continued-fraction orbit criterion requires further results."))));
    }
}
