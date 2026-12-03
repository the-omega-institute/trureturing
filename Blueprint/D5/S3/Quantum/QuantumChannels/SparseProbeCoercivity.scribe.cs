using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class SparseProbeCoercivityDocument : IScribeDocumentDefinition
{
    private const string Prefix="D5/S3/Quantum/QuantumChannels/SparseProbeCoercivity.";
    private static DocumentBlock Node(string id,string name,Formula f,string text,DescribeRole role=DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix+name),H(name),
            StatementSource.FromAuthor(Disp(f)),AssessedProvenance.FromRepo(),Blocks(Paragraph(Text(text))),role);
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coordinate basis and one unit vector of full support control the Hilbert--Schmidt distance to scalar matrices.",
        H("Complex sparse-probe coercivity"),Blocks(
            Node("hs-square","hsSq",Definition("hsSq",false),"hsSq is the sum of the squared complex moduli of all matrix entries."),
            Node("off-square","offSq",Definition("offSq",true),"offSq is the corresponding sum over unequal row and column indices."),
            Node("survival-loss","survivalLoss",LossFormula(false),"The survival loss is the squared norm of Cv minus the squared modulus of its inner product with the unit probe v. For a complete Kraus family its sum is the loss of the rank-one survival event."),
            Node("probe-loss","probeLoss",LossFormula(true),"The coordinate losses sum to offSq. The additional probe contributes survivalLoss, so there are d+1 survival events."),
            Node("residual-identity","residual_identity",ResidualIdentityFormula(),"For a unit vector v, subtracting the orthogonal projection of x onto v reduces its squared norm by exactly the squared modulus of their complex inner product.",DescribeRole.Lemma),
            Node("hs-split","hs_split",SplitFormula(),"Separating the diagonal entries gives the Hilbert--Schmidt decomposition.",DescribeRole.Lemma),
            Node("sparse-probe-coercivity","sparse_probe_coercivity",CoercivityFormula(),
                "Let c be the complex inner product of v with Cv, and let B be the off-diagonal part of C. The diagonal residual (Cii-c)vi is (Cv-cv)i-(Bv)i. Its squared norm is at most twice the sum of the two squared norms. The unit-vector Cauchy--Schwarz estimate bounds the squared norm of Bv by offSq. Full support bounds the unweighted diagonal residual by its weighted counterpart divided by mu. The trace mean minimizes the unweighted residual, giving the displayed coefficient mu/(2+mu). The argument allows arbitrary complex matrices; no real, Hermitian, or unital condition is present.",DescribeRole.Theorem),
            new DocumentBlock.Section(H("The sharp two-fidelity process bound in every dimension"), Blocks(
                Paragraph(Text(
                    "Fiurášek and Sedlák give a tight two-qubit bound and ask whether their multi-qubit "
                    + "construction is optimal. The following argument gives the exact minimum over all "
                    + "channels on a complex space of dimension d ≥ 2. Write F for average computational-basis "
                    + "survival fidelity, G for uniform-superposition survival fidelity, and T for process "
                    + "fidelity against the reference unitary. Compare the outputs after applying the inverse "
                    + "reference unitary. Every pair (F,G) in the unit square has an attaining channel.")),
                Paragraph(Text(
                    "Let R = d − 1, c = (d²F − R² − 1)/2 and c₀ = −G + √((1−G)(R²−G)). "
                    + "The minimum is zero for c ≤ c₀. For c ≥ c₀ it is the square of "
                    + "[(1+c)√G − √((1−G)(R²−c²))]/d. At the boundary both formulas give zero. "
                    + "For d a power of two, this reproduces Eqs. (55) and (56) of the paper.")),
                Paragraph(Text(
                    "Use the normalized Choi matrix J with the input factor first, so its input marginal is I/d. "
                    + "Write s for the uniform unit vector, g = s ⊗ s, Φ = Σᵢ |ii⟩/√d, and D for the projection "
                    + "onto the span of |ii⟩. Thus F = Tr(JD), G = d⟨g,Jg⟩ and T = ⟨Φ,JΦ⟩. "
                    + "The input projections P = |s⟩⟨s| ⊗ I and Q = I−P have masses 1/d and R/d under J. "
                    + "Write Φ = g/√d + √(R/d)v for the unit vector v in the Q sector. "
                    + "By the reverse triangle inequality for J^(1/2), ⟨v,Jv⟩ ≥ h²/(dR) "
                    + "for h = d√T−√G, so |h| ≤ R.")),
                Paragraph(Text(
                    "Take an orthonormal basis xⱼ of the diagonal subspace orthogonal to Φ. "
                    + "The compression of P to this subspace is I/d, because its matrix elements between "
                    + "|ii⟩ and |kk⟩ equal δᵢₖ/d. The normalized projections zⱼ = √d P xⱼ and "
                    + "wⱼ = √(d/R) Q xⱼ are orthonormal frames perpendicular to g and v in their "
                    + "respective sectors. The squared norms of J^(1/2) applied to these frames sum "
                    + "to at most (1−G)/d and (R²−h²)/(dR), respectively. Taking the triangle inequality "
                    + "in the direct sum on the index j gives "
                    + "F−T ≤ [√(1−G) + √(R²−h²)]²/d². Expanding gives "
                    + "c ≤ √G h + √(1−G)√(R²−h²).")),
                Paragraph(Text(
                    "Since h ≥ −√G, the increasing branch of the upper semicircle expression starts "
                    + "at c₀ and reaches R at h = R√G. For c ≥ c₀ the least feasible h is "
                    + "c√G − √((1−G)(R²−c²)), as follows by writing h/R as a cosine with angle "
                    + "in [0,π]. This also handles G = 0 and G = 1. Converting h back to T gives the bound.")),
                Paragraph(Text(
                    "For attainment, set a = √(G/d), b = h/√(dR), p = (1−G)/d and q = R/d−b². "
                    + "Use the Choi matrix given by the sum of outer products of ξ = ag+bv and "
                    + "ηⱼ = √(p/R) zⱼ+√(q/R) wⱼ. It is positive with trace one and with input "
                    + "mass 1/d in the s direction. Simultaneous permutations fix ξ and act "
                    + "identically on the z and w frames, so the input marginal has constant diagonal "
                    + "and constant off-diagonal. Its s mass and trace then force the marginal to be I/d. "
                    + "The constructed matrix attains equality in the diagonal-subspace bound.")),
                Paragraph(Text(
                    "At h = −√G the construction gives T = 0 and c = c₀. A cyclic shift unitary "
                    + "has identically zero basis fidelities and process fidelity, and has G = 1. "
                    + "Postcomposing it with the diagonal roots-of-unity phase gives those same zero "
                    + "fidelities and G = 0. Mix the resulting channels to realize F = T = 0 at any G. "
                    + "Mixing that channel with the threshold channel fills the remaining zero branch.")),
                Paragraph(Text(
                    "For a fixed weight on the superposition probe and equal weights on the basis "
                    + "probes, this theorem also gives the exact finite-error envelope discussed "
                    + "by Lin and Li. At fixed T, maximize the weighted fidelity over G using "
                    + "the attained upper formula for F and the domain |d√T−√G| ≤ R. "
                    + "The smallest T whose maximum meets the observed fidelity requirement "
                    + "is the exact certification value. The bound uses static input-output tests "
                    + "and the trace-preserving Choi marginal.")))))));
    private static Formula V(string n) => F.Id(n);
    private static Formula N => Seq(Mathbb, Grp(V("N")));
    private static Formula R => Seq(Mathbb, Grp(V("R")));
    private static Formula C => Seq(Mathbb, Grp(V("C")));
    private static Formula Call(string n, params Formula[] x) => new Formula.FunctionCall(FormulaIdentifier.Create(n), [.. x]);
    private static Formula.BoundVariable B(string n, Formula t) => new(FormulaIdentifier.Create(n), t);
    private static Formula All(Formula.BoundVariable[] b, Formula p) => new Formula.BindMany(FormulaQuantifier.ForAll, [.. b], p);
    private static Formula Rel(Formula x, FormulaRelationOperator r, Formula y) => new Formula.Relation(x, r, y);
    private static Formula Eq(Formula x, Formula y) => Rel(x, FormulaRelationOperator.Equal, y);
    private static Formula Le(Formula x, Formula y) => Rel(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Frac(Formula x, Formula y) => new Formula.Fraction(x,y);
    private static Formula Fin(Formula d) => Call("Fin",d);
    private static Formula Mat(Formula d) => Call("Matrix",Fin(d),Fin(d),C);
    private static Formula Vec(Formula d) => Seq(Fin(d), Sp, To, Sp, C);
    private static Formula Sum(string i, Formula domain, Formula f) => Seq(F.Sum, Underscore, Grp(V(i), Sp, Colon, Sp, domain), Sp, f);
    private static Formula Parenthesized(Formula x) => Seq(Open, x, Close);
    private static Formula At(Formula f, params Formula[] x) => Seq(f, Sp, Parenthesized(x.Length == 1 ? x[0] : Seq(x[0], Comma, Sp, x[1])));
    private static Formula Norm(Formula x) => Call("normSq",x);

    private static Formula Definition(string name,bool off)
    {
        Formula d=V("d"), m=V("M"), i=V("i"), j=V("j");
        Formula x=Norm(At(m,i,j));
        if(off) x=Call("ite",Eq(i,j),Num(0),x);
        return All([B("d",N),B("M",Mat(d))],Eq(Call(name,m),Sum("i",Fin(d),Sum("j",Fin(d),x))));
    }
    private static Formula LossFormula(bool combined)
    {
        Formula d=V("d"), m=V("M"), v=V("v"), i=V("i");
        Formula value=combined?Add(Call("offSq",m),Call("survivalLoss",m,v)):
            Sub(Sum("i",Fin(d),Norm(At(Call("mulVec",m,v),i))),
                Norm(Sum("i",Fin(d),Mul(Call("conj",At(v,i)),At(Call("mulVec",m,v),i)))));
        return All([B("d",N),B("M",Mat(d)),B("v",Vec(d))],Eq(Call(combined?"probeLoss":"survivalLoss",m,v),value));
    }
    private static Formula SplitFormula()
    {
        Formula d=V("d"),m=V("M"),i=V("i");
        return All([B("d",N),B("M",Mat(d))],Eq(Call("hsSq",m),Add(Call("offSq",m),Sum("i",Fin(d),Norm(At(m,i,i))))));
    }
    private static Formula CoercivityFormula()
    {
        Formula d=V("d"),m=V("M"),v=V("v"),mu=V("mu"),i=V("i");
        Formula h=And(Rel(Num(0),FormulaRelationOperator.LessThan,d),And(Eq(Sum("i",Fin(d),Norm(At(v,i))),Num(1)),
            And(Rel(Num(0),FormulaRelationOperator.LessThan,mu),All([B("i",Fin(d))],Le(mu,Norm(At(v,i)))))));
        return All([B("d",N),B("M",Mat(d)),B("v",Vec(d)),B("mu",R)],Imp(h,
            Le(Mul(Frac(mu,Add(Num(2),mu)),Sub(Call("hsSq",m),Frac(Norm(Call("trace",m)),d))),Call("probeLoss",m,v))));
    }
    private static Formula ResidualIdentityFormula()
    {
        Formula d=V("d"), x=V("x"), v=V("v"), i=V("i"), c=V("c");
        Formula norm=Sum("i",Fin(d),Norm(At(v,i)));
        Formula value=Sum("i",Fin(d),Mul(Call("conj",At(v,i)),At(x,i)));
        Formula identity=Eq(Sum("i",Fin(d),Norm(Sub(At(x,i),Mul(c,At(v,i))))),
            Sub(Sum("i",Fin(d),Norm(At(x,i))),Norm(c)));
        return All([B("d",N),B("x",Vec(d)),B("v",Vec(d))],
            Imp(Eq(norm,Num(1)),Seq(Operatorname,Grp(V("let")),Sp,c,Sp,Colon,F.Eq,Sp,value,
                Semi,Sp,identity)));
    }

}
