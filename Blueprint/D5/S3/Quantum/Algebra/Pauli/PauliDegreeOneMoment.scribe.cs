using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Pauli;

internal sealed class PauliDegreeOneMomentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/Pauli/PauliDegreeOneMoment.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp fourth-moment estimate for complex qubit operators supported on Pauli words of weight at most one.",
        H("The fourth moment of degree-one Pauli operators"),
        Blocks(
            Paragraph(Text("Use the actual I, X, Y, Z matrices on n qubits, with the usual imaginary Y entries. Degree at most one allows an arbitrary complex identity coefficient and arbitrary complex single-site Pauli coefficients. Hermiticity, positivity and trace zero are not assumed. Write S(B)=Re Tr(B†B) and T(B)=Re Tr((B†B)^2).")),
            Describe.Lean(DescribeId.Create("pauli-degree-one-fourth-moment"),
                DeclarationHandle.Create(Prefix+"degree_one_fourth_moment"),
                H("The sharp moment bound"),
                StatementSource.FromAuthor(Disp(All("n",Nat(),
                    All("B",Register(),Imp(Call("HasDegree",D(1),V("B")),Le(Left(),Right())))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand B=aI+sum_i b_i·σ_i and let A=|a|^2, r_i=sum_k |b_ik|^2, s_i=sum_k b_ik^2, R=sum_i r_i and U=sum_i s_i. The normalized second moment is A+R. The normalized fourth moment equals A^2+4AR+2R^2+2 Re(conj(a)^2 U)+|U|^2-2 sum_i |s_i|^2. Tensor traces eliminate singleton sites, and single-site Pauli multiplication supplies the remaining local terms. The inequalities |U|≤R and |U|^2≤n sum_i |s_i|^2 reduce the estimate for n at least two to a square proportional to (nA-R)^2. The zero-site case is scalar equality. For one site, the difference 2(A+R)^2-T(B)/2 is the squared modulus |a^2-s|^2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-degree-one-fourth-moment-sharpness"),
                DeclarationHandle.Create(Prefix+"degree_one_fourth_moment_sharp"),
                H("Equality occurs for every natural n"),
                StatementSource.FromAuthor(Disp(All("n",Nat(),
                    Ex("B",Register(),And(Call("HasDegree",D(1),V("B")),
                        Ne(V("B"),D(0)),Eq(Left(),Right())))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit operator I+sum_i Z_i has nonzero identity coefficient and attains equality for every n, including zero: A=1, R=n and s_i=r_i=1. Dividing the inequality by 2^(2n)(n+1) gives the sharp normalized coefficient (3n+1)/(n+1). At n=3 this coefficient is 5/2, and the unnormalized bound is 16T(B)≤5S(B)^2."))),
                DescribeRole.Theorem),
            Paragraph(Text("This moment estimate applies to every complex degree-one operator. It supplies a norm obstruction used in Pauli tomography; the estimate alone does not state a uniqueness-among-all-states criterion or resolve the general UDP-to-UDA question.")))));
    private static Formula V(string s)=>F.Id(s);
    private static Formula Nat()=>new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Register()=>Call("RegisterMatrix",V("n"));
    private static Formula Call(string s,params Formula[] xs)=>new Formula.FunctionCall(FormulaIdentifier.Create(s),[..xs]);
    private static Formula P(Formula x)=>Seq(Open,x,Close);
    private static Formula All(string s,Formula t,Formula x)=>new Formula.Bind(FormulaQuantifier.ForAll,FormulaIdentifier.Create(s),t,x);
    private static Formula Ex(string s,Formula t,Formula x)=>new Formula.Bind(FormulaQuantifier.Exists,FormulaIdentifier.Create(s),t,x);
    private static Formula Eq(Formula x,Formula y)=>new Formula.Relation(x,FormulaRelationOperator.Equal,y);
    private static Formula Ne(Formula x,Formula y)=>new Formula.Not(Eq(x,y));
    private static Formula Le(Formula x,Formula y)=>new Formula.Relation(x,FormulaRelationOperator.LessThanOrEqual,y);
    private static Formula Imp(Formula x,Formula y)=>new Formula.Logic(P(x),FormulaLogicOperator.Implies,P(y));
    private static Formula Add(Formula x,Formula y)=>new Formula.Binary(x,FormulaBinaryOperator.Add,y);
    private static Formula Mul(Formula x,Formula y)=>new Formula.Binary(x,FormulaBinaryOperator.Multiply,y);
    private static Formula Left()=>Mul(Mul(new Formula.Power(D(2),V("n")),P(Add(V("n"),D(1)))),Call("T",V("B")));
    private static Formula Right()=>Mul(P(Add(Mul(D(3),V("n")),D(1))),new Formula.Power(Call("S",V("B")),D(2)));
    private static Formula And(params Formula[] xs)
    {
        Formula r=P(xs[^1]);
        for(int i=xs.Length-2;i>=0;i--)r=new Formula.Logic(P(xs[i]),FormulaLogicOperator.And,r);
        return r;
    }
}
