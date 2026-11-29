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
            DescribeDeclaration("primary_commutator", "Primary Virasoro mode commutator",
                "For a highest-weight state of weight h whose mode zero under the conformal state is translation, commuting Lₘ past its mode j gives ((m+1)(h−1)−j) times its mode m+j."),
            DescribeDeclaration("translation_mode_of_conformal", "Modes of a translated state",
                "When the conformal mode at index zero is translation, the nth mode of a translated state is −n times mode n−1 of the original state."),
            DescribeDeclaration("lowerVacuumWords", "Ordered vacuum words below weight twelve",
                "Enumerate the lists with entries at least two and length at most five summing to n, then retain the weakly decreasing lists. The weight n ranges from zero through eleven.",
                DescribeRole.Definition),
            DescribeDeclaration("lowerVacuumWord", "An indexed lower vacuum word",
                "Take the word at the specified index in the ordered list of vacuum words of weight n below twelve.",
                DescribeRole.Definition),
            DescribeDeclaration("lower_word_valid", "Entries of an indexed lower word",
                "Every Virasoro index in a lower vacuum word is strictly greater than one."),
            DescribeDeclaration("lower_word_weight", "Weight of an indexed lower word",
                "The sum of the indices in each indexed vacuum word of weight n below twelve is n."),
            DescribeDeclaration("descendantLevel_lower_eq_word_span", "Spanning words below weight twelve",
                "Under the Virasoro relations, the full vacuum descendant level of weight n below twelve is the complex span of its indexed ordered words."),
            DescribeDeclaration("vacuumWord_pair_word", "Ward evaluation of a vacuum Gram entry",
                "For a left vacuum word and a right vacuum word whose entries exceed one, the invariant pairing equals their integral vacuum Gram entry under the normalized symmetric form and Virasoro adjoint."),
            DescribeDeclaration("vacuum_mode_mem_descendantLevel", "Virasoro action on a vacuum level",
                "The mode Lₘ maps the weight-n vacuum descendant level into the vacuum level of weight n−m."),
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
                "A primary basis of size 42,987,519, an injective primary embedding, the ordinary grade-three conformal 11-design, and finite-dimensional nondegenerate ambient grades four through eleven give the hypotheses of positive-mode annihilation. The residual lies in grade twelve and is killed by every positive Virasoro mode. The primary commutator gives L₀ eigenweight twelve on the Casimir, and the Virasoro commutator gives the same eigenweight on its vacuum projection."))));
}
