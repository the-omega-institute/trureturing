using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.LinearMap;

internal sealed class CyclicAnnihilatorPairingDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/LinearAlgebra/LinearMap/CyclicAnnihilatorPairing.annihilator_complement_iff";

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);

    private static Formula Statement()
    {
        Formula k = Id("K"), v = Id("V"), w = Id("W"), gamma = Id("Gamma"),
            kappa = Id("kappa"), q = Id("q"), a = Id("A"), b = Id("B"), r = Id("r"), ell = Id("ell");
        Formula hypotheses = And(Call("ScalarCommutation", gamma, kappa, q),
            And(Call("LeftNondegenerate", kappa),
                And(Call("LeftAnnihilates", ell, gamma, a),
                    And(Call("RightAnnihilates", gamma, b, r),
                        And(Call("Cyclic", gamma, r), NotEqual(ell, Num(0)))))));
        Formula dimensions = Equal(Add(Call("finrank", k, a), Call("finrank", k, b)),
            Call("finrank", k, v));
        Formula criterion = new Formula.Logic(Call("IsCompl", a, b), FormulaLogicOperator.Iff,
            And(NotEqual(Call("ell", r), Num(0)), dimensions));
        Formula body = new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, criterion);
        body = All("ell", Call("LinearFunctionals", k, w), body);
        body = All("r", w, body);
        body = All("B", Call("Submodules", k, v), body);
        body = All("A", Call("Submodules", k, v), body);
        body = All("q", k, body);
        body = All("kappa", Call("ScalarCoefficientFunctions", k, v), body);
        body = All("Gamma", Call("LinearOperatorFamilies", k, v, w), body);
        body = All("W", Call("VectorSpaces", k), body);
        body = All("V", Call("FiniteDimensionalVectorSpaces", k), body);
        return All("K", Id("Fields"), body);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a scalar-commuting cyclic representation, complementary coefficient subspaces that annihilate a functional and a vector certify a nonzero pairing. A nonzero pairing together with the dimension balance gives the converse.",
        H("Annihilator geometry and a global pairing"), Blocks(
            Paragraph(Text("Let K be any field, V a finite-dimensional K-vector space, and W any K-vector space. A linear map Gamma sends a coefficient v in V to an endomorphism of W. Fix q in K and a scalar function kappa on V×V such that Gamma(a)Gamma(b)z + q Gamma(b)Gamma(a)z = kappa(a,b)z for every a,b in V and z in W. Left nondegeneracy means that kappa(a,b)=0 for every b forces a=0. No separate bilinearity assumption on kappa is needed.")),
            Paragraph(Text("Choose a cyclic vector r: the K-linear span of all finite ordered Gamma-words applied to r is W. The empty word acts as the identity. Choose a nonzero linear functional ell on W and coefficient subspaces A,B of V. For every a in A and every z in W require ell(Gamma(a)z)=0; for every b in B require Gamma(b)r=0. The left condition kills the whole functional, rather than asserting a condition on an unrelated ket representing it.")),
            Describe.Lean(DescribeId.Create("criterion"), DeclarationHandle.Create(Result),
                H("Complementarity exactly detects a nonzero pairing and dimension balance"),
                StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The subspaces A and B are complementary in V if and only if ell(r) is nonzero and dim(A)+dim(B)=dim(V). The formula predicates ScalarCommutation, LeftNondegenerate, LeftAnnihilates, RightAnnihilates and Cyclic have exactly the quantified meanings given above. Only the coefficient space V is required to be finite-dimensional.")),
                    Paragraph(Text("To obtain the nonzero pairing from complementarity, let S be the span of all words with letters in A applied to r. It contains r and is preserved by each Gamma(a), since an A-letter can be prefixed to a word. A letter b in B can be moved through an A-word by the scalar commutation law. Each commutation leaves a shorter word and a term with b moved one position to the right. At the right end Gamma(b)r=0. Induction on word length therefore proves that Gamma(b) preserves S. When A+B=V, every Gamma(v) preserves S, so cyclicity implies S=W.")),
                    Paragraph(Text("If ell(r)=0, ell vanishes on the empty A-word and on every nonempty A-word: its first letter belongs to A and kills ell. It then vanishes on S=W, contradicting ell being nonzero. This argument uses neither finite-dimensionality nor nondegeneracy of kappa, and it never divides by q.")),
                    Paragraph(Text("For the other direction, let a lie in A∩B and apply ell to the scalar commutation law evaluated on r. Both operator terms vanish, giving kappa(a,b)ell(r)=0 for every b. Nonzero ell(r) and left nondegeneracy force a=0. Thus A and B are disjoint; the dimension balance makes their sum all of V. The usual dimension formula for complementary subspaces supplies the remaining implication.")),
                    Paragraph(Text("The subspaces may be chosen inside the full left-functional and right-vector annihilators. Taking the two full kernels gives the corresponding exact-annihilator criterion. With q=1 the commutation law has the CAR form; with q=−1 it has the CCR form. These are algebraic uses of the same statement. A concrete fermionic or polynomial representation must still supply its actual operators, cyclicity and annihilation laws.")),
                    Paragraph(Text("The cyclicity assumption matters. In a direct sum of two identical fermionic representations, put r in the first copy and support ell on the second. Their pairing is zero, while the coefficient annihilators can remain the complementary creation and annihilation subspaces. The operator orbit of r stays in the first copy, so it does not satisfy cyclicity on the direct sum.")),
                    Paragraph(Text("The pure-spinor transversality criterion for the bilinear Mukai pairing is a related classical instance; see "), Ref("D5/L/LinearAlgebra/gualtieri2004generalizedcomplex"), Text(". Applying the present criterion to an actual Hilbert bra and ket requires their correct functional and coefficient-space correspondence. The theorem assumes no Hilbert norm, positivity, adjoint splitting, topological closure or finite-dimensionality of W, and makes no empirical or physical-realization claim."))),
                DescribeRole.Theorem))));
}
