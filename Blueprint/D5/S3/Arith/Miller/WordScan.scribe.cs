using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Miller;

internal sealed class WordScanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Powering and single-base Miller residue testing",
        H("Powering and single-base Miller residue testing"), Blocks(
            Describe.Lean(DescribeId.Create("miller-word-scan-code"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.code"),
                H("A short-circuit square scan"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The fifteen instructions begin at address twenty and exit at address thirty-five. " +
                    "Register three contains the current residue, eight the natural-number target, " +
                    "nine the remaining comparison count, and ten the output bit. The scan compares " +
                    "before squaring and omits the square after its last failed comparison."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-scan-first-hit"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.firstHit"),
                H("The earliest matching residue"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The initial natural number v is compared literally, and subsequent residues " +
                    "are obtained by squaring modulo n. In the execution theorem v is below n. " +
                    "The function returns the least index below k whose residue equals t, or none " +
                    "if all k comparisons fail. An empty scan has no match. Equality here is " +
                    "equality of natural numbers: a target at least n is not normalized modulo n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-scan-cost"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.scanCost"),
                H("Exact scan time"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "An empty scan takes two instructions. A first match at index j takes " +
                    "8 + 11j instructions. A nonempty scan with no match takes 11k - 3. " +
                    "Each continuing failure costs eleven instructions; either terminal comparison " +
                    "costs six, in addition to the two setup instructions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-scan-frame"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.Frame"),
                H("The preserved caller state"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The combined block preserves both tapes and every memory cell outside " +
                    "registers two, three, four, five, seven, nine and ten. No word bound is " +
                    "imposed on those untouched caller cells."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-power-scan-runs"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.power_scan_runs"),
                H("Exact execution of the composed blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "For any seven-instruction prefix and any continuation, take n at least two, " +
                        "reduced accumulator y and base x, fitting exponent e and target t, and " +
                        "a comparison count k at most two to the word length w. Assume w is at " +
                        "least twice the binary size of n, the power-block entry conditions, " +
                        "and registers eight and nine equal t and k. Set v = y times x to the e " +
                        "modulo n, let h be its first matching index, and let d be that index " +
                        "or k - 1 when absent. The combined machine reaches address thirty-five " +
                        "after 9 size(e) + 4 countTrue(bits(e)) + 1 + scanCost(k,h) instructions.")),
                    Paragraph(Text(
                        "The final exponent register is zero; register ten is the hit bit and is one " +
                        "exactly when some j below k satisfies v^(2^j) % n = t as natural numbers. " +
                        "Register three contains v to the power two to the d " +
                        "modulo n. Register nine is k - d on a hit and zero otherwise. The result " +
                        "also characterizes the returned index as the earliest match and preserves " +
                        "the caller frame.")),
                    Paragraph(Text(
                        "The positive-count loop uses the invariant with exact time 6 + 11d. " +
                        "The product of a residue with itself fits because it is below n squared. " +
                        "The sum of the two truncated differences fits because at most one is " +
                        "nonzero. The boundary k = two to the w is meaningful for arbitrary " +
                        "natural-number memory contents, although it is not a fitting input word.")),
                    Paragraph(Text(
                        "For a Miller round, the target is n - 1 and the exponent is the odd part " +
                        "of n - 1. This block handles the successive minus-one comparisons. " +
                        "The initial-one branch is supplied by the single-base test below. " +
                        "Primality correctness still needs exponent decomposition, base enumeration " +
                        "and a sufficient bound on the bases."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("miller-word-single-base-code"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.testCode"),
                H("A complete single-base residue test"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The thirty-two instructions start at address seven and exit at address thirty-nine. " +
                    "After modular powering, division of one by the residue detects precisely residue one, " +
                    "including the natural-division convention one divided by zero equals zero. " +
                    "That branch sets the output bit and skips the square scan. Otherwise the scan " +
                    "begins at address twenty-four; all its internal labels are shifted by four."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miller-word-single-base-runs"),
                DeclarationHandle.Create("D5/S3/Arith/Miller/WordScan.power_test_runs"),
                H("Single-base correctness and exact execution time"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text(
                        "For any seven-instruction prefix and continuation, assume n is at least two, " +
                        "x is below n, e is below two to the word length w, and w is at least twice " +
                        "the binary size of n. The initial state satisfies the power-block conditions " +
                        "with accumulator one; register eight is n - 1 and register nine is k, " +
                        "where k is at most two to the w. Put v = x^e % n, h = firstHit(n,n-1,k,v), " +
                        "and P = 9 size(e) + 4 countTrue(bits(e)) + 1. The machine exits at " +
                        "address thirty-nine after T = P + 4 when v equals one, and " +
                        "T = P + 2 + scanCost(k,h) otherwise.")),
                    Paragraph(Text(
                        "Register two is zero. Register ten is exactly one on the initial-one branch, " +
                        "and exactly the indicator that h is present otherwise. Thus the output is " +
                        "one precisely when v equals one or some j below k has v^(2^j) % n = n - 1. " +
                        "Both tapes and the caller frame are preserved. In all cases T is at most " +
                        "9 size(e) + 4 countTrue(bits(e)) + max(5,11k).")),
                    Paragraph(Text(
                        "The scan induction allows its entry address to vary and supplies the " +
                        "address-twenty-four scan directly. The earliest-hit characterization gives " +
                        "scanCost(k,h) + 3 at most max(5,11k). Zero scans are allowed, as is " +
                        "the raw-memory counter k equal to two to the w. Reloading the same natural counter through a bounded-word instruction " +
                        "stores k modulo two to the w; preserving its literal value therefore " +
                        "requires k strictly below that bound. The theorem does not assert that passing a single base implies primality."))),
                DescribeRole.Theorem))));
}
