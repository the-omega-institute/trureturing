using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class OddPrimeJetGroupDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetGroup.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full original odd-prime jet group", H("Coherent lifts of actual labels"), Blocks(
            Paragraph(Text("Let p be every odd prime, including three, F=ZMod p, and K a finite F-algebra field in an arbitrary independent universe. Suppose |K|=p^n with n at least one. For A:Fin(n-1) to K put q(x)=sum_i A_i(x^(p^(i+1))-x), R=sum_i A_i, and V=Polynomial.degreeLT K p. All linear operators and equivalences below are only F-linear. The original action is rho_x=exp(xD+q(x)D^(p-1)); its labels are the original additive group Multiplicative K.")),
            Paragraph(Text("G is the subgroup of pairs (P,phi) in GL_F(V) times Aut(Multiplicative K) satisfying P rho_x=rho_(phi(x)) P for every original label x. Its label projection has image S. The finite original-pair classification forces each label of S uniquely to have phi(x)=c sigma(x), with c a unit, sigma an F-algebra automorphism, and A_i=c^(-w_i) sigma(A_i), w_i=p^(i+1)-p+1. Thus S is the actual label stabilizer, rather than a group of independently chosen coefficient data.")),
            Claim("coherentLift_intertwines", "oddprimejetgroup-lift", "Every original operator intertwines",
                Parameters(All("g", Call("S", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A")),
                    All("x", Call("Multiplicative", F.Id("K")), All("v", Call("V", F.Id("p"), F.Id("K")),
                        Eq(Call("T", F.Id("g"), Call("rho", F.Id("A"), F.Id("x"), F.Id("v"))),
                            Call("rho", F.Id("A"), Call("label", F.Id("g"), F.Id("x")), Call("T", F.Id("g"), F.Id("v"))))))),
                "Write H=shear(-R), where shear(b)=I+b topShear. The degree lift B_g has coefficient j equal to c^(-j) sigma(v_j). The lift is T_g=H^(-1) B_g H. Since B_(gh)=B_g B_h, these lifts form a genuine group homomorphism. The same fixed H appears at every composition, so its adjacent inverse cancels exactly. The normalized coefficient function is q(x)+Rx=sum_i A_i x^(p^(i+1)); its weighted transformation proves intertwining of infinitesimal operators, and the existing finite-exponential bridge proves intertwining for every original representation operator."),
            Claim("unique_factorization", "oddprimejetgroup-factor", "Unique actual factorization",
                Parameters(All("z", Call("G", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A")),
                    Call("ExistsUnique", Call("product", Call("C", F.Id("A")), Call("S", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A"))),
                        Call("kernelSectionFiber", F.Id("A"), F.Id("z"))))),
                "C is the kernel of the actual label projection, embedded as original pairs (X,id). It is exactly the group of invertible operators in the full actual commutant. For each z the unique factors are s=project(z) and k=z section(s)^(-1). Multiplication uses ordinary operator composition. The action on C is actual conjugation by section(s)."),
            Claim("semidirectEquiv", "oddprimejetgroup-semidirect", "The original group is a semidirect product",
                Parameters(Call("MulEquiv", Call("G", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A")),
                    Call("SemidirectProduct", Call("C", F.Id("A")), Call("S", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A")), Call("conjugation", F.Id("A"))))),
                "Mathlib SemidirectProduct.lift maps (k,s) to k section(s). The unique-factorization proof makes it bijective. This splits the full original group over its entire actual label stabilizer. It does not assert that the separate scalar/Galois projection of that stabilizer splits: such a further projection can remain nonsplit."),
            Claim("commutant_cardinality", "oddprimejetgroup-kernel-count", "The unrestricted kernel count",
                Parameters(Eq(Call("card", Call("C", F.Id("A"))),
                    Mul(Sub(Pow(F.Id("p"), F.Id("n")), D(1)), Pow(F.Id("p"),
                        Add(Mul(F.Id("n"), Sub(F.Id("p"), D(2))), Mul(F.Id("n"), F.Id("n"))))))),
                "The existing unique Toeplitz coordinates and unit criterion supply one nonzero leading scalar, p-2 arbitrary field scalars, and an entirely unrestricted T in End_F(K). The latter has F-dimension n squared. The degree coordinates reserve c_0=0 and use c_(p-1) for the leading shift scalar; no coefficient is counted twice."),
            Claim("full_cardinality", "oddprimejetgroup-full-count", "The full group count",
                Parameters(Eq(Call("card", Call("G", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A"))),
                    Mul(Mul(Sub(Pow(F.Id("p"), F.Id("n")), D(1)), Pow(F.Id("p"),
                        Add(Mul(F.Id("n"), Sub(F.Id("p"), D(2))), Mul(F.Id("n"), F.Id("n"))))),
                        Call("card", Call("S", F.Id("p"), F.Id("K"), F.Id("n"), F.Id("A")))))),
                "The label-stabilizer factor multiplies the commutant-unit count. The commutant alone never supplies the full group order. The source reuses the native original-pair classification, the actual commutant theorem, and Mathlib semidirect products and finite-dimensional cardinality. No literature-priority claim is made."))));

    private static DocumentBlock Claim(string name, string id, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Mul(Formula x, Formula y) => Seq(x, Star, y);
    private static Formula Add(Formula x, Formula y) => Seq(x, Plus, y);
    private static Formula Sub(Formula x, Formula y) => Seq(x, Minus, y);
    private static Formula Pow(Formula x, Formula y) => Sup(x, y);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Parameters(Formula body) =>
        All("p", Nat(), All("K", Call("FiniteFieldOver", Call("ZMod", F.Id("p"))),
            All("n", Nat(), All("A", Call("Function", Call("Fin", Sub(F.Id("n"), D(1))), F.Id("K")),
                new Formula.Logic(Call("OddPrimeCardinality", F.Id("p"), F.Id("K"), F.Id("n")),
                    FormulaLogicOperator.Implies, body)))));
}
