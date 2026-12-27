using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapOwnerTotalsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.";
    private static readonly Formula TrueValue = F.Id("true");
    private static readonly int[] Scores = [6595,6512,6532,6594,6590,6594,6595,6562,6591,6594,6591,6592,6560,6592,6572,6570,6588,6586,6549,6585,6594,6559,6591,6594,6556];

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact unequal positive cosine caps below two on the original connected 160-cell CFMP carrier.",
        H("Actual finite small-cap endpoint certificate"),
        Blocks(
            Paragraph(Text("The 25 cap numerators use denominator 1000000 and the actual protected orbitRows owner order. actualKeys maps each protected (a,b,row) to (a,b,min row); capActualKey looks up the existing literal key at each actual cell. capActual is an explicit finite memo of those values; the actual key equality is separately verified for every protected face-color slot and every cell. endpointWord reconstructs the original selected edge and four transverse edge caps with compPair. floorActual resolves an indexed endpoint row only if its entire five-entry word equals this reconstructed actual word; a mismatch maps to zero, which cannot pass coverage.")),
            Paragraph(Text("endpointFloors is a fixed list of 231 exact integer words and positive milliradian floors. exactEndpointCheck demands word length five, a positive floor below 1500, positive scaled numerator and radicands and positive degree-six Taylor lower numerator, and the exact strict squared inequality n^2 Q^2 < R S P^2. Integer formulas scale cosine numerator and radicands by 1000000^3. The table does not depend on a numerical evaluation of a cosine or pi.")),
            Node("small-cap-actual-occurrence-coverage","Coverage of all 960 actual owner occurrences","literal_occurrence_coverage",
                And(Eq(Call("sum",Call("map",F.Id("occurrenceCount"),F.Id("orbitRows"))),Num(960)),Eq(Call("all",F.Id("orbitRows"),F.Id("everyOccurrenceCovered")),TrueValue)),
                "ownerOccurrences(b,row) traverses each left orbit index t and the actual paired right faceMove b t. The computed occurrenceCount is its length. everyOccurrenceCovered checks that every floor in ownerFloorWord is positive. floorActual is zero unless the indexed table entry has the entire actual reconstructed endpoint word, so a missing or mismatched row cannot pass."),
            Node("small-cap-exact-owner-floor-sums","Exact literal owner floor sums","literal_owner_sums",
                Eq(F.Id("ownerScores"),Call("List",Scores.Select(x=>(Formula)Num(x)).ToArray())),
                "Sum the actual ownerFloorWord, not a separately supplied row count. All 25 sums are evaluated in original orbitRows order."),
            Node("small-cap-target-margin","Uniform derived 6512 milliradian margin and strict rational full-turn excess","literal_target_margin",
                Eq(Call("all",F.Id("ownerScores"),F.Id("targetMarginCheck")),TrueValue),
                "targetMarginCheck(s) is the conjunction 6512<=s, 45584<=7*s, 44000<7*s. The proof rewrites using the already computed literal_owner_sums before exact integer decision."),            
            Paragraph(Text("The final aggregate imports the actual five verified owner-word groups and uses them to prove occurrence coverage and target totals, not the global continuous theorem. The separate co-volume box proof applies the existing FourCycleEnvelopes.cosine_mixed_comparison and PositiveFlatClassification to those actual words, the Taylor lower angle bound, and strict inward gradient signs. No new native proof of the continuous box-to-metric argument or geometric gluing is asserted. Prior CFMPPhysicalCarrierTransport already establishes ordinary physical full-turn angles and paired-face metric transport on this carrier with larger caps; the new certificate is the quantitative small-box sharpening, not first existence.")))));

    private static DocumentBlock Node(string id,string title,string decl,Formula statement,string proof) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix + decl),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),DescribeRole.Theorem);

    private static Formula Num(int value) => F.D(value.ToString(System.Globalization.CultureInfo.InvariantCulture).Select(c => (byte)(c - '0')).ToArray());
    private static Formula Call(string n,params Formula[] a)=>new Formula.Apply(F.Id(n),[..a]);
    private static Formula And(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
}
