using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.LinearMap;

internal sealed class FiniteFamilySeparationDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/LinearAlgebra/LinearMap/FiniteFamilySeparation.orthonormal_separation_iff";

    private static Formula Bind(FormulaQuantifier quantifier, string name, string domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), Id(domain), body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula AllIndices(Formula body) =>
        Bind(FormulaQuantifier.ForAll, "i", "I", Bind(FormulaQuantifier.ForAll, "j", "I", body));
    private static Formula ExistsVector(string name, Formula body) => Bind(FormulaQuantifier.Exists, name, "E", body);

    private static Formula Statement()
    {
        Formula u = Id("u"), v = Id("v"), i = Id("i"), j = Id("j"), x = Id("x");
        Formula image(Formula index, Formula vector) => Call("A", index, vector);
        Formula contrast = new Formula.Absolute(Call("inner", image(i, u), image(j, v)));
        Formula tests = AllIndices(Iff(Equal(contrast, Num(0)), Equal(i, j)));
        Formula frame = And(Equal(new Formula.Norm(u), Num(1)),
            And(Equal(new Formula.Norm(v), Num(1)), Equal(Call("inner", u, v), Num(0))));
        Formula observability = ExistsVector("u", ExistsVector("v", And(frame, tests)));
        Formula distinct = ExistsVector("x", Ne(image(i, x), image(j, x)));
        Formula opposite = ExistsVector("x", Ne(image(i, x), new Formula.Negate(image(j, x))));
        Formula required = AllIndices(new Formula.Logic(Ne(i, j), FormulaLogicOperator.Implies,
            And(distinct, opposite)));
        Formula rank = new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, Call("rank", Id("E")));
        Formula families = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("A"),
            Call("LinearIsometricEquivalenceFamilies", Id("I"), Id("E")), Iff(observability, required));
        return Bind(FormulaQuantifier.ForAll, "E", "RealInnerProductSpaces",
            new Formula.Logic(rank, FormulaLogicOperator.Implies,
                Bind(FormulaQuantifier.ForAll, "I", "FiniteIndexTypes", families)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single orthonormal pair tests equality of indices in a finite family of real orthogonal operators on an inner product space of algebraic dimension at least two precisely when operators at distinct indices are never equal up to sign.",
        H("Separating a finite family of orthogonal operators"), Blocks(
            Paragraph(Text("Let E be a real inner product space of algebraic dimension at least two. Let I be a finite index type and take a family A of linear isometric equivalences from E onto itself, indexed by I. For two inputs u,v, compare the absolute inner product of A(i)u and A(j)v for each ordered pair of indices.")),
            Describe.Lean(DescribeId.Create("criterion"), DeclarationHandle.Create(Result),
                H("A common orthonormal pair for every comparison"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("A single ordered orthonormal pair u,v detects equality of all indices by a zero absolute inner product of A(i)u and A(j)v exactly when each pair of distinct indices gives operators that differ both from each other and from each other's negative. The two witnesses x on the right may be different.")),
                    Paragraph(Text("If the operators differ up to sign, their two coincidence subspaces at each distinct index pair are proper. Over the infinite field of real numbers, a finite union of proper subspaces leaves a nonzero vector u outside all of them. For every unequal i,j, the vector q=A(j)⁻¹A(i)u lies outside the line through u. Indeed, q and u have the same norm, so a real scalar relating them would have to be +1 or −1.")),
                    Paragraph(Text("The line of u is finite-dimensional and equals its double orthogonal complement. Since the ambient dimension is at least two, the orthogonal complement of u contains a nonzero vector, including when the ambient space is infinite-dimensional or incomplete. For each unequal i,j its intersection with the orthogonal complement of q is proper, since otherwise q would belong to the orthogonal complement of u⊥, which is the line through u. Choose a nonzero v in the orthogonal complement of u outside the union of these intersections. Each unequal pair gives a nonzero cross inner product, while a common isometry preserves the zero inner product. Normalizing u and v preserves the zero test.")),
                    Paragraph(Text("Conversely, for distinct indices the cross inner product is nonzero. Agreement of the two operators on u, either with the same sign or with opposite signs, would force this inner product to vanish by isometry and orthogonality. This proves both required distinctions. Empty and singleton index types also satisfy the criterion.")),
                    Paragraph(Text("The assumptions limit the test in concrete ways. In dimension one even a singleton has no orthonormal input pair. For a countable family on the real inner product space of finitely supported sequences, take the identity and the sign change at each single coordinate. These maps are pairwise distinct up to sign. For every first input u there is a coordinate outside its support. The corresponding sign change fixes u, so its cross reading against the identity vanishes for every v orthogonal to u.")),
                    Paragraph(Text("A complex scalar can preserve the norm at phases other than the two real signs. The identity and multiplication by i are distinct up to sign, yet the cross reading vanishes on every orthonormal pair. Surjectivity also matters. On real finitely supported sequences, embed one copy into the even coordinates and another into the odd coordinates. The two embeddings differ up to sign and their ranges are orthogonal, so every cross reading is zero.")),
                    Paragraph(Text("For a fixed finite family with an unequal pair, a separating frame gives a positive minimum of the finitely many absolute off-diagonal readings. Its value depends on the family. On the real plane, compare the identity with rotation by a nonzero angle θ close to zero. Every orthonormal frame gives absolute cross reading |sin θ|, which tends to zero with θ. A numerical lower bound for a concrete family therefore needs its own calibration."))),
                DescribeRole.Theorem))));
}
