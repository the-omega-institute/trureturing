using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Pauli;

internal sealed class PauliDegreeRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Pauli degree bounds the rank of any nonzero complex qubit operator, with exact equality examples.",
        H("The sharp Pauli degree–rank bound"),
        Blocks(
            Paragraph(Text("Use the actual I, X, Y, Z matrices, with Y(0,1)=-i and Y(1,0)=i. A Pauli label on n qubits is a function Fin n to Fin 4. Its weight counts nonidentity factors. An operator has degree at most d if it is a complex linear combination of labels of weight at most d. No Hermitian, positivity or trace assumption is imposed.")),
            Describe.Lean(DescribeId.Create("pauli-degree-rank-lower-bound"),
                DeclarationHandle.Create(Prefix + "rank_lower_bound"),
                H("A nonzero degree-d operator has rank at least two to the n minus d"),
                StatementSource.FromAuthor(Disp(All("n",Nat(),All("d",Nat(),All("M",Register(),
                    Imp(Call("HasDegree",V("d"),V("M")),Imp(Ne(V("M"),D(0)),
                        Le(Bound(),Call("rank",V("M")))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bound is 2^(n-d), with natural subtraction. It includes n=0, d=0 and d greater than n. The induction splits off the first qubit. A nonzero off-diagonal block has one lower degree and already supplies the rank bound. When both off-diagonal blocks vanish, the ranks of the two diagonal blocks add. Their difference controls the lower-degree Z slice when one diagonal block vanishes; otherwise the two inductive bounds add."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-degree-rank-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_sharp_degree_rank"),
                H("The bound is attained at every degree from zero to n"),
                StatementSource.FromAuthor(Disp(All("n",Nat(),All("d",Nat(),Imp(Le(V("d"),V("n")),
                    Ex("M",Register(),And(Call("HasDegree",V("d"),V("M")),Ne(V("M"),D(0)),
                        Eq(Call("rank",V("M")),Bound())))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with identity factors and attach a rank-one coordinate projector (I+Z)/2 on each of d selected qubits. Each attachment raises the degree cutoff by one and preserves rank while doubling the ambient dimension. The resulting nonzero operator has rank exactly 2^(n-d). This is sharpness for the full complex operator class."))),
                DescribeRole.Theorem),
            Paragraph(Text("This algebraic result was developed as an input to the Pauli UDP/UDA tomography question. It does not prove the universal implication from pure-state uniqueness among pure states to uniqueness among all states, and it constructs no pure-versus-mixed counterexample. The present module is a formalization contribution; global novelty is not asserted.")))));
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
    private static Formula Bound()=>new Formula.Power(D(2),new Formula.Binary(V("n"),FormulaBinaryOperator.Subtract,V("d")));
    private static Formula And(params Formula[] xs)
    {
        Formula r=P(xs[^1]);
        for(int i=xs.Length-2;i>=0;i--)r=new Formula.Logic(P(xs[i]),FormulaLogicOperator.And,r);
        return r;
    }
}
