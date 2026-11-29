using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirVacuumProjectionDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-casimir-vacuum-projection-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weight-twelve Casimir vacuum projection at central charge 48",
        H("Weight-twelve Casimir vacuum projection at central charge 48"),
        Blocks(
            Paragraph(Text("The Casimir Ward calculation and rational coordinates are due to lexa-ms in the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The primary commutator and translation identity come from C48MixedPrimaryTrace.lean, and the bounded word enumeration comes from C48VacuumWordTrace.lean at the same checkpoint. The lower Gram blocks and the residual primarity argument come from C48CasimirTrace.lean at c4fe17a12b08ed8ba60ea990a1d7e621c1af435d.")),
            Paragraph(Text("Work over ℂ with the central-charge-48 Virasoro relations and the lower-grade hypotheses of C48LowerPairTrace, including a symmetric complex bilinear form normalized on the vacuum. Grade one vanishes. The image of P is the grade-three primary summand and L₀ acts on it by 3. Translation is L₋₁. The form pulls back to the nondegenerate form s on P, sends L₋ᵣ to Lᵣ under adjunction, and sends the jth mode of an embedded primary to minus its (4−j)th mode.")),
            DescribeDeclaration("virasoro_casimir", "Positive Virasoro action on ordinary Casimirs",
                "For integers n and m with m>0, Lₘ takes the ordinary Casimir Cₙ to (n+2m−3)Cₙ₋ₘ. In each dual-basis summand the positive mode kills the dual primary, leaving the primary commutator against mode 5−n."),
            DescribeDeclaration("casimir_zero", "The weight-zero Casimir",
                "At weight zero the Casimir is minus the size of the chosen basis times the vacuum. The primary adjoint turns mode 5 into minus the creation mode, and each dual-basis term pairs to −1."),
            DescribeDeclaration("vacuumWord_pair_casimir", "Ward pairings with vacuum descendants",
                "For a word of positive integers, transfer its negative Virasoro modes across the form in reverse order. Acting on the Casimir whose weight is the sum of the word gives the product of Ward coefficients times the weight-zero Casimir. Pairing with the normalized vacuum gives the corresponding Gram right-hand side."),
            DescribeDeclaration("vacuumWordTwelve", "The twenty-one words at weight twelve",
                "Index the descending partitions of twelve into parts at least two by Fin 21, in the order used for rows and columns of the Gram matrix.",
                DescribeRole.Definition),
            DescribeDeclaration("vacuumCoeffTwelve", "Rational projection coordinates",
                "The twenty-one rational coordinates solve the vacuum Gram system for a primary basis of size 42,987,519. The right-hand side is −42,987,519 times the weight-three Ward factor for each word.",
                DescribeRole.Definition),
            DescribeDeclaration("descendantLevel_twelve_eq_word_span", "Spanning the weight-twelve vacuum level",
                "The partition words span the full weight-twelve Virasoro vacuum descendant level. The word ordering theorem reduces to descending words with parts at least two, and a finite check covers all such words of sum twelve."),
            DescribeDeclaration("vacuumProjectionTwelve", "The vacuum projection vector",
                "Form the linear combination of vacuum words with the rational projection coordinates embedded in ℂ.",
                DescribeRole.Definition),
            DescribeDeclaration("casimirResidualTwelve", "The Casimir residual",
                "Subtract the vacuum projection vector from the ordinary weight-twelve Casimir.",
                DescribeRole.Definition),
            DescribeDeclaration("vacuumLevel_twelve_nondegenerate", "Nondegeneracy of the weight-twelve vacuum form",
                "The 21 by 21 Gram matrix has nonzero rational elimination pivots. The elimination proof gives a trivial kernel over ℂ. The Ward matrix agrees with the bilinear form on the spanning words, so the restricted form on the full vacuum level is nondegenerate."),
            DescribeDeclaration("casimirTwelve_vacuumProjection", "Orthogonal vacuum projection of the weight-twelve Casimir",
                "For a primary basis of size 42,987,519, the projection vector is in the full weight-twelve vacuum level and the Casimir residual pairs to zero with that level. The exact row identities equate the projection and Casimir pairings on each spanning word. Nondegeneracy gives uniqueness of the projection."),
            DescribeDeclaration("vacuumProjectionTwelve_square", "Invariant bilinear square of the vacuum projection",
                "Pair the projection with itself by multiplying each rational coordinate by the corresponding Ward right-hand side and summing. This gives exactly 4863602296470227101155 / 3685616 for the vacuum projection vector."),
            DescribeDeclaration("weightTwelve_trace_sub_vacuum", "Weight-twelve zero-mode trace defect",
                "For a primary basis of size 42,987,519 with injective embedding, let x have weight twelve and let v lie in the weight-twelve vacuum level with x−v orthogonal to that level. The actual grade-three zero-mode trace at x minus that at v equals minus the pairing of the weight-twelve Casimir residual with x. Orthogonality kills the vacuum diagonal on x−v, and the even Casimir sign gives the minus sign."),
            DescribeDeclaration("vacuumLevel_nondegenerate_below_twelve", "Nondegeneracy below weight twelve",
                "For every integer n from zero through eleven, the normalized symmetric form with the Virasoro adjoint is nondegenerate on the weight-n vacuum descendant level. The descending partitions of n into parts at least two span the level. The rational Gram blocks have nonzero pivots, and the same elimination proof gives a trivial kernel over ℂ."),
            DescribeDeclaration("casimir_mem_vacuum_below_twelve", "Lower Casimir membership under an 11-design",
                "Assume that the primary embedding is injective, grade three is an ordinary conformal 11-design, and the ambient grades four through eleven are finite dimensional with nondegenerate restricted forms. Every nonnegative Casimir of weight below twelve belongs to its vacuum level. The trace identity gives membership in weights four through eleven. The vacuum and conformal lines and the vanishing of grade one give weights zero through two, and L₁ applied to C₄ gives 3C₃."),
            DescribeDeclaration("casimirResidualTwelve_primary", "Positive modes annihilate the residual",
                "For a primary basis of size 42,987,519, suppose that all nonnegative lower Casimirs belong to their vacuum levels and all those levels have nondegenerate restricted forms. The residual lies in grade twelve. For 1 ≤ m ≤ 12, its Lₘ image lies in the weight-(12−m) vacuum level by the Ward identity. Adjointness against that level tests the residual against weight-twelve vacuum descendants, so orthogonality and nondegeneracy kill the image. For m > 12, the negative grade vanishes."),
            DescribeDeclaration("casimirResidualTwelve_primary_of_trace_design", "The weight-twelve primary condition under an 11-design",
                "A primary basis of size 42,987,519, an injective primary embedding, the ordinary grade-three conformal 11-design, and finite-dimensional nondegenerate ambient grades four through eleven give the hypotheses of positive-mode annihilation. The residual lies in grade twelve and is killed by every positive Virasoro mode. The primary commutator gives L₀ eigenweight twelve on the Casimir, and the Virasoro commutator gives the same eigenweight on its vacuum projection."),
            Paragraph(Text("The ordinary Gram and its lower-product consequence are due to lexa-ms, C48CasimirTrace.lean at 9799aa3c151cac0b3bf51e28dd852ad643a09bce. The weight-eight vacuum membership premise can be supplied by casimirEight_mem_vacuum or by the weight-eight case of casimir_mem_vacuum_below_twelve.")),
            DescribeDeclaration("crossingVacuumScalar", "The nine ordinary Casimir scalars",
                "For a complex external weight p, the table records the scalar polynomials for Casimir weights zero through eight in increasing order. The entries at weights zero and one are −42,987,519 and zero, respectively.",
                DescribeRole.Definition),
            DescribeDeclaration("crossing_vacuum_casimir_pair", "Casimir zero-mode pairings through weight eight",
                "Assume a primary basis of size 42,987,519 and that the weight-eight Casimir lies in its vacuum level. For each Casimir weight j from zero through eight, insert its mode j−1 on a highest-weight vector x with L₀x=px and pair with a highest-weight vector y. This gives crossingVacuumScalar p j times the pairing of x with y. The vacuum Gram rows certify each projection, and the paired Borcherds iterate evaluates its words."),
            DescribeDeclaration("fourthCrossingScalar", "The fourth crossing scalar",
                "The fourth scalar is −p(27737p³−249633p²+749611p−750810)/72.",
                DescribeRole.Definition),
            DescribeDeclaration("fourthCrossingScalar_ne_zero", "Nonvanishing of the fourth scalar",
                "At each integral external weight p≥4 the fourth scalar is nonzero. Writing p=4+n gives a cubic with positive coefficients and positive constant term inside the factor −p/72."),
            DescribeDeclaration("all_weight_ordinary_gram", "The ordinary Gram at every integral weight at least four",
                "Under the same vacuum membership and basis size hypotheses, take x in grade p≥4 with L₀x=px and take x and y killed by all positive Virasoro modes. Sum the pairings of the dual-basis and basis lowering modes on x and y into grades 3≤k<p, with coefficient (p−k)² at grade k. The result is minus the fourth crossing scalar times the pairing of x with y. The Borcherds relation at indices (4, 3, −3) gives the fourth moment, and the odd primary adjoint gives the minus sign."),
            DescribeDeclaration("all_weight_lower_product_orthogonal_eq_zero", "Lower products detect every primary in the tested subspace",
                "In a subspace of grade p≥4 on which L₀ acts by p, all positive Virasoro modes vanish, and the restricted form is nondegenerate, a vector orthogonal to all products of basis primaries with states in grades 3≤k<p is zero. The adjoint identifies these orthogonality tests with the summands of the ordinary Gram, and the fourth scalar is nonzero."))));
}
