using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ElegantJoint;

internal sealed class OddTunableEJMDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM.";
    private static DocumentBlock Node(string id, string name, string title, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(title + "."))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact four-generator punctured support, physical Pauli crossing coefficients and exceptional five-qubit counts for all odd tunable EJMs.",
        H("Binary support cancellation for odd-qubit Elegant Joint Measurements"),
        Blocks(
            Paragraph(Text("Pauwels and Gisin, Phys. Rev. A 114, L050402 (2026), arXiv:2607.16020v2 Section IV.3, leave a universal cosine-law tunable EJM family for odd n at least five open. The companion full analytic proof and exact literal circuit replay solve that range. This native module formalizes its actual sixteen-point binary subspace, fifteen-point puncture, exact oriented crossing sets, adjacent and final-bit character cancellation, literal interior X and Y crossing coefficients, and all fifteen exact five-qubit signed-root counts. The physical circuit-to-Pauli-mask conjugations, complex quarter-root conversion, and continuous cosine-law Bloch vector conclusion are in the independently reviewed written proof and replay, not claimed fully native here.")),
            Node("code", "code", "Actual alternating binary code", DescribeRole.Definition),
            Node("support", "support", "Punctured phase support", DescribeRole.Definition),
            Node("code-zero", "code_zero", "Code contains zero", DescribeRole.Theorem),
            Node("code-add", "code_add", "Actual code is additive", DescribeRole.Theorem),
            Node("code-injective", "code_injective", "All 16 codewords are distinct", DescribeRole.Theorem),
            Node("translation-mem-iff", "translation_mem_iff", "Translation inside the code preserves membership", DescribeRole.Theorem),
            Node("inside-crossing-iff", "inside_crossing_iff", "Inside translation has one puncture crossing", DescribeRole.Theorem),
            Node("outside-crossing", "outside_crossing", "Outside translation has disjoint coset", DescribeRole.Theorem),
            Node("adjacent", "adjacent", "Actual adjacent-pair Pauli shift", DescribeRole.Definition),
            Node("adjacent-not-in-code", "adjacent_not_in_code", "Adjacent shift lies outside actual code", DescribeRole.Theorem),
            Node("adjacent-parity", "adjacentParity", "Adjacent parity on the support code", DescribeRole.Definition),
            Node("adjacent-parity-add", "adjacentParity_add", "Actual adjacent character is additive", DescribeRole.Theorem),
            Node("adjacent-parity-witness", "adjacentParity_witness", "Every adjacent parity is nonzero on the code", DescribeRole.Theorem),
            Node("bit-sign", "bitSign", "Exact integer sign of a binary bit", DescribeRole.Definition),
            Node("character-sum-zero", "character_sum_zero", "Nonzero binary characters cancel exactly", DescribeRole.Theorem),
            Node("adjacent-character-cancellation", "adjacent_character_cancellation", "Actual adjacent character cancellation", DescribeRole.Theorem),
            Node("unit-word", "unitWord", "Actual single-coordinate shift", DescribeRole.Definition),
            Node("unit-left-mem", "unit_left_mem", "First-coordinate shift lies in code", DescribeRole.Theorem),
            Node("unit-right-mem", "unit_right_mem", "Last low-coordinate shift lies in code", DescribeRole.Theorem),
            Node("unit-last-mem", "unit_last_mem", "Final-coordinate shift lies in code", DescribeRole.Theorem),
            Node("adjacent-last-not-in-code", "adjacent_last_not_in_code", "Internal Y shift lies outside actual code", DescribeRole.Theorem),
            Node("support-finset", "supportFinset", "Actual finite phase support", DescribeRole.Definition),
            Node("support-finset-card", "supportFinset_card", "Actual phase support has fifteen strings", DescribeRole.Theorem),
            Node("code-character", "codeCharacter", "Full binary character on the support code", DescribeRole.Definition),
            Node("code-character-add", "codeCharacter_add", "Full code character is additive", DescribeRole.Theorem),
            Node("final-character-cancellation", "final_character_cancellation", "Actual final-coordinate character cancels", DescribeRole.Theorem),
            Node("support-finset-mem", "supportFinset_mem", "Finite support agrees with punctured code", DescribeRole.Theorem),
            Node("crossing-finset", "crossingFinset", "Actual oriented crossing-edge endpoints", DescribeRole.Definition),
            Node("crossing-finset-inside-eq", "crossingFinset_inside_eq", "Actual inside crossing set is singleton", DescribeRole.Theorem),
            Node("crossing-finset-outside-eq", "crossingFinset_outside_eq", "Actual outside crossing set is the full punctured support", DescribeRole.Theorem),
            Node("support-sum-add-origin", "support_sum_add_origin", "Exact puncture sum and full parameter sum", DescribeRole.Theorem),
            Node("internal-x-crossing-coefficient", "internal_X_crossing_coefficient", "Actual internal X crossing coefficient equals one", DescribeRole.Theorem),
            Node("internal-y-crossing-coefficient", "internal_Y_crossing_coefficient", "Actual final-frequency Y crossing coefficient equals one", DescribeRole.Theorem),
            Node("tail-mask", "tailMask", "Physical tail Z mask", DescribeRole.Definition),
            Node("internal-ymask", "internalYMask", "Physical internal Y character mask", DescribeRole.Definition),
            Node("actual-internal-y-coefficient", "actual_internal_Y_coefficient", "Actual physical internal Y mask has crossing coefficient one", DescribeRole.Theorem),
            Node("support5", "support5", "Exceptional five-qubit phase support", DescribeRole.Definition),
            Node("cross-phase5", "crossPhase5", "Five-qubit exact crossing phase", DescribeRole.Definition),
            Node("cross-count5", "crossCount5", "Five-qubit exact crossing multiplicity", DescribeRole.Definition),
            Node("cross-counts5", "crossCounts5", "Five-qubit signed-root multiplicities", DescribeRole.Definition),
            Node("five-qubit-exact-cross-counts", "five_qubit_exact_cross_counts", "All fifteen five-qubit physical Pauli counts verified exactly", DescribeRole.Theorem)
        )));
}
