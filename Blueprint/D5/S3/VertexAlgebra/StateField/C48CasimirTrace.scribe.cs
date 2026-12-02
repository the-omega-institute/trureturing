using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CasimirTraceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CasimirTrace.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("c48-casimir-trace-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed Casimir pairings and conformal trace designs at central charge 48",
        H("Signed Casimir pairings and conformal trace designs at central charge 48"),
        Blocks(
            Paragraph(Text("The Lean proofs come from the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48CasimirTrace.lean. The trace and projection criterion follows Gerald Höhn, Conformal Designs based on Vertex Operator Algebras, §2 and Theorem 2.3 (arXiv math/0701626). The results below use the explicit grade-three splitting and mode adjoints.")),
            Paragraph(Text("For the pairing and vacuum results, work over ℂ with the c=48 Virasoro relations, the symmetric bilinear form and lower-grade hypotheses of C48LowerPairTrace, and zero grade one. The injective map i from P has image the grade-three primary summand, and its pullback of the form is the nondegenerate form s on P. The grade-three split identifies the remaining line with L₋₃ of the vacuum. Translation is L₋₁, the Virasoro adjoint sends L₋ᵣ to Lᵣ, and the adjoint of the jth mode of an embedded weight-three primary is minus its (4−j)th mode.")),
            DescribeDeclaration("casimir", "Ordinary Casimir",
                "For integer h, sum the (5−h)th mode of each embedded basis vector applied to its embedded s-dual basis vector, over a finite basis of P.",
                DescribeRole.Definition),
            DescribeDeclaration("casimirEight", "Weight-eight Casimir",
                "The ordinary Casimir at h=8 uses mode −3.",
                DescribeRole.Definition),
            DescribeDeclaration("projectedZeroModeAt", "Primary compression of a homogeneous zero mode",
                "Use a linear equivalence from P × ℂ to grade three to conjugate the grade-three block of the zero mode of a weight-h state. Include P as the first factor and read the first component of the output.",
                DescribeRole.Definition),
            DescribeDeclaration("projectedZeroMode", "Weight-eight primary zero mode",
                "At weight eight the primary compression uses ordinary mode 7.",
                DescribeRole.Definition),
            DescribeDeclaration("splitOfRange", "Grade-three splitting for the primary embedding",
                "The grade-three linear equivalence sends (p, a) to the sum of the embedded primary i(p) and a times the vacuum descendant L₋₃ of the vacuum.",
                DescribeRole.Definition),
            DescribeDeclaration("primary_highest", "Positive modes on embedded primaries",
                "If the image of i is the embedded grade-three primary submodule, then Lᵣ annihilates i(p) for every p in P and every positive integer r."),
            DescribeDeclaration("casimir_pair_eq_signed_trace", "Signed Casimir pairing",
                "Pairing the ordinary Casimir of weight h with a homogeneous state v of weight h gives −(−1)^h times the trace of the primary compression of v's zero mode. The primary adjoint contributes the initial minus sign. Pairing skew symmetry against a dual primary kills the positive translation powers and gives the parity factor. Pairing the remaining mode against that dual primary extracts a diagonal entry."),
            DescribeDeclaration("casimir_pair_eq_neg_trace", "Even-weight Casimir pairing",
                "For even h the pairing is minus the primary zero-mode trace."),
            DescribeDeclaration("casimirEight_pair_eq_neg_trace", "Weight-eight Casimir pairing",
                "The weight-eight Casimir pairs with a weight-eight state as minus the trace of its primary zero-mode compression."),
            DescribeDeclaration("trace_eq_primary_of_vacuum_orthogonal", "Trace on the vacuum orthogonal complement",
                "Assume h≥4, a finite-dimensional primary summand, translation L₋₁ and the Virasoro adjoint. If a weight-h state is orthogonal to the full weight-h vacuum level, adjunction makes both relevant Ward pairings vanish. The vacuum diagonal of its grade-three zero mode is zero, so the full trace equals the primary compression trace."),
            DescribeDeclaration("trace_eq_primary_of_highest", "Grade-three trace of a highest-weight insertion",
                "Assume h≥4, a finite-dimensional primary summand and translation L₋₁. If every strictly positive Virasoro mode kills the weight-h insertion, the two Ward terms vanish, so the full grade-three trace equals the primary compression trace."),
            DescribeDeclaration("casimirTwelve_pair_eq_neg_trace", "Weight-twelve primary one-point coefficient",
                "If a weight-twelve state is killed by every strictly positive Virasoro mode, the two Ward pairings vanish and its zero mode has zero vacuum diagonal. The weight-twelve Casimir pairs with that state as minus the full grade-three zero-mode trace at q in the c=48 one-point series."),
            DescribeDeclaration("primary_mem_grade_three", "The embedded primary has grade three",
                "If the image of the embedding is the primary summand mapped from grade three to the ambient algebra, every embedded primary lies in grade three."),
            DescribeDeclaration("casimir_mem_grade", "Homogeneity of the ordinary Casimir",
                "If the image of i is the embedded grade-three primary submodule, then every summand in the ordinary Casimir lies in grade h by the homogeneous mode law, for every integer h."),
            DescribeDeclaration("GradeThreeConformalTraceDesign", "Grade-three conformal trace design",
                "A linear projection preserves each grade, takes it into the corresponding Virasoro vacuum descendant level, fixes the vacuum, is idempotent and commutes with strictly positive Virasoro modes. The trace identity matches the full grade-three zero-mode traces of a homogeneous state and its projection for weights from zero through the design strength t.",
                DescribeRole.Definition),
            DescribeDeclaration("casimir_mem_vacuum_of_trace_vanishing", "Vacuum membership from vanishing traces",
                "Assume h≥4 and a finite-dimensional grade h with nondegenerate restricted form. If the full grade-three trace vanishes on every grade-h state orthogonal to all weight-h vacuum descendants, the ordinary Casimir belongs to their span. The two Ward pairings kill the vacuum diagonal on this orthogonal complement. The signed pairing then gives zero there, and the double orthogonal identifies the vacuum span."),
            DescribeDeclaration("casimir_mem_vacuum_of_trace_design", "Vacuum membership under a trace design",
                "Assume 4≤h≤t and a finite-dimensional grade h with nondegenerate restricted form. A grade-three trace design of strength t puts the weight-h ordinary Casimir in the Virasoro vacuum descendant span. Commutation with positive modes shows by induction that the projection's kernel is orthogonal to the vacuum descendants. Nondegeneracy makes the projection zero on their orthogonal complement, so the design identity supplies the needed trace vanishing."),
            DescribeDeclaration("casimirEight_mem_vacuum", "Weight-eight vacuum membership",
                "Assume finite-dimensional grade eight with nondegenerate restricted form. If the full grade-three trace vanishes on weight-eight states orthogonal to the weight-eight vacuum descendants, the weight-eight Casimir is in their span. A grade-three trace design of strength at least eight supplies that vanishing by the preceding argument."))));
}
