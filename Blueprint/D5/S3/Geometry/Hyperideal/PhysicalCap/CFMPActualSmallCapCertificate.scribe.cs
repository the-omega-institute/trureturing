using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.";
    private static readonly Formula TrueValue = F.Id("true");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact unequal positive cosine caps below two on the original connected 160-cell CFMP carrier.",
        H("Actual finite small-cap endpoint certificate"),
        Blocks(
            Paragraph(Text("The 25 cap numerators use denominator 1000000 and the actual protected orbitRows owner order. actualKeys maps each protected (a,b,row) to (a,b,min row); capActualKey looks up the existing literal key at each actual cell. capActual is an explicit finite memo of those values; the actual key equality is separately verified for every protected face-color slot and every cell. endpointWord reconstructs the original selected edge and four transverse edge caps with compPair. floorActual resolves an indexed endpoint row only if its entire five-entry word equals this reconstructed actual word; a mismatch maps to zero, which cannot pass coverage.")),
            Paragraph(Text("endpointFloors is a fixed list of 231 exact integer words and positive milliradian floors. exactEndpointCheck demands word length five, a positive floor below 1500, positive scaled numerator and radicands and positive degree-six Taylor lower numerator, and the exact strict squared inequality n^2 Q^2 < R S P^2. Integer formulas scale cosine numerator and radicands by 1000000^3. The table does not depend on a numerical evaluation of a cosine or pi.")),
            Node("actual-small-caps-in-cube","Twenty-five exact caps strictly between one and two","small_caps_strict",
                And(Eq(Call("length",F.Id("smallCaps")),Num(25)),Eq(Call("all",F.Id("smallCaps"),F.Id("strictCubeCheck")),TrueValue)),
                "Direct decidable arithmetic checks the complete literal cap list; strictCubeCheck(b) is the conjunction 1000000<b<2000000."),
            Node("small-cap-endpoint-table-exact","Every endpoint row satisfies the rational cosine certificate","endpoint_table_exact",
                And(Eq(Call("length",F.Id("endpointFloors")),Num(231)),Eq(Call("all",F.Id("endpointFloors"),F.Id("exactEndpointCheck")),TrueValue)),
                "Evaluate exactEndpointCheck on the complete table using only Int and Nat operations. Every row passes positivity and the strict rational squared comparison."),
            Node("small-cap-cache-matches-actual-key","Every cap memo equals the actual protected owner-key lookup","literal_cap_cache_matches_keys",
                Eq(Call("all",F.Id("pairs"),F.Id("everyCellKeyCheck")),TrueValue),
                "For each one of the six protected face-color pairs and every cell in List.range 160, decide capActual(a,b,t)=capActualKey(a,b,t). These finite equalities are split into eight-slot groups and recombined. No supplied cap memo equality is assumed."),
            Paragraph(Text("The native statements are the exact finite endpoint arithmetic and actual cap cache correspondence, not the global continuous theorem. The separate co-volume box proof applies the existing FourCycleEnvelopes.cosine_mixed_comparison and PositiveFlatClassification to those actual words, the Taylor lower angle bound, and strict inward gradient signs. No new native proof of the continuous box-to-metric argument or geometric gluing is asserted. Prior CFMPPhysicalCarrierTransport already establishes ordinary physical full-turn angles and paired-face metric transport on this carrier with larger caps; the new certificate is the quantitative small-box sharpening, not first existence.")))));

    private static DocumentBlock Node(string id,string title,string decl,Formula statement,string proof) =>
        Describe.Lean(DescribeId.Create(id),DeclarationHandle.Create(Prefix + decl),H(title),
            StatementSource.WithoutFormula(),AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),DescribeRole.Theorem);

    private static Formula Num(int value) => F.D(value.ToString(System.Globalization.CultureInfo.InvariantCulture).Select(c => (byte)(c - '0')).ToArray());
    private static Formula Call(string n,params Formula[] a)=>new Formula.Apply(F.Id(n),[..a]);
    private static Formula And(Formula a,Formula b)=>new Formula.Logic(a,FormulaLogicOperator.And,b);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
}
