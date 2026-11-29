using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class Q43MuCoactionGradingDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading.";
    private const string Digest =
        "Cyclic gradings and Kummer coordinates from a group algebra coaction.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(
        ScribeNode.Create(
            Digest,
            H("Cyclic gradings from coactions"),
            Blocks(
                Paragraph(Text(
                    "Let K be a field, T a commutative K-algebra, and n a natural number. "
                    + "Write H for the additive group algebra of ZMod n over K and e_i "
                    + "for its basis element at i. Fix a K-algebra map rho from T to "
                    + "T tensor_K H. For the finite direct sum and the Kummer presentation "
                    + "assume n is positive. The construction includes n = 1 and remains "
                    + "valid when the characteristic divides n.")),
                Statement("IsCoaction", "Right coaction identities",
                    "The counit sends e_i to 1 and the comultiplication sends e_i to e_i tensor e_i. "
                    + "Applying the counit in the second factor after rho and applying the right "
                    + "unitor gives the identity on T. Applying rho in the first factor after rho "
                    + "and reassociating gives the same map as applying comultiplication in the "
                    + "second factor after rho.", DescribeRole.Definition),
                Statement("weightSpace", "Weight spaces",
                    "The weight-i submodule is the kernel of rho minus the linear map sending x "
                    + "to x tensor e_i.", DescribeRole.Definition),
                Statement("mem_weightSpace_zero", "Degree zero is the invariant space",
                    "An element has weight zero exactly when rho sends it to itself tensored "
                    + "with the identity of H."),
                Statement("grading", "The internal cyclic grading",
                    "For positive n and a coaction, applying the j-th coefficient in the last "
                    + "factor of coassociativity puts that coefficient of rho(x) in weight j. "
                    + "The counit makes the sum of these coefficients equal to x. "
                    + "On a weight-i element all other coefficients vanish, which verifies "
                    + "the inverse on the direct sum. The algebra map property puts 1 in "
                    + "weight zero and products in the sum of the two weights.", DescribeRole.Definition),
                Statement("gradingCoaction_eq", "Recovery of the algebra map",
                    "For positive n and a coaction, the coaction of the constructed "
                    + "grading agrees with rho as a K-algebra map. Both agree on each "
                    + "homogeneous summand."),
                Statement("canonicalMap", "The coaction canonical map",
                    "The map from T tensor_K T to T tensor_K H sends a tensor a tensor b to "
                    + "(a tensor 1) rho(b).", DescribeRole.Definition),
                Statement("scalar_of_invariant", "Scalar invariants from injectivity",
                    "Suppose T is nontrivial and the canonical map is injective. For an "
                    + "invariant x, the images of x tensor 1 and 1 tensor x are equal. "
                    + "Faithfully flat exactness then writes x as the image of a scalar. "
                    + "Every nontrivial algebra over a field is faithfully flat as a module."),
                Statement("exists_kummer_coordinate", "Kummer coordinates from a coaction",
                    "Suppose n is positive, T is nontrivial, rho satisfies the right coaction "
                    + "identities, every invariant is the image of a scalar, and "
                    + "1 tensor e_1 has a preimage under the canonical map. Surjectivity "
                    + "supplies that preimage. There are units s in K and v in T, and a "
                    + "K-algebra equivalence from AdjoinRoot (X^n - C s) to T. It sends "
                    + "the root to v, which has weight one and whose n-th power is the "
                    + "scalar image of s. For every i, weight i is the image of the "
                    + "K-span of the i.val-th power of the adjoined root."))));
}
