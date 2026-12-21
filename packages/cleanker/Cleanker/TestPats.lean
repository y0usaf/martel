namespace Cleanker.TestPats

def testDirNames : String := " __snapshots__ __tests__ checks spec specs test test-data test_data testdata testing tests "
def fixtureDirNames : String := " __snapshots__ data fixture fixtures golden goldens snapshots testdata "
def codeExts : String := " bash c cc cjs cpp cs cxx dart el ex exs fs go h hh hpp java js jsx kt lisp lua mjs nix php pl py pyi r rb rs scala sh swift ts tsx zsh "
def dataExts : String := " csv json snap toml tsv txt yaml yml "
def commonBasenames : String := " __init__.py build.rs common.py common.rs helpers.py helpers.rs index.js index.ts index.tsx lib.rs main.rs mod.rs setup.py support.py utils.py utils.rs "
def safeCalls : String := " Err None Ok Some String Vec abs after afterEach all and any as_bytes assert assert_eq assert_equal assert_matches assert_ne assert_raises await before beforeEach bin bool case catch chr debug_assert debug_assert_eq debug_assert_ne default deftest del describe dict divmod else enumerate except expect filter finally float for format from from_str from_utf8 global hex id if in int is isinstance issubclass it lambda len let list loop map match max min new nonlocal not or ord parametrize parse pass pow raise raises range repr return reversed round set sizeof skip slice sorted str sum super switch test to_bytestring to_str try try_from try_into tuple vec while with xfail yield zip "
def rsStdModules : String := " alloc any arc ascii borrow cell cmp convert core fmt hash hint iter marker mem num ops option ptr rc refcell result slice str string vec "
def pyStdModules : String := " array binascii bisect calendar collections contextlib csv dataclasses decimal difflib enum fnmatch fractions functools hashlib heapq hmac itertools json math numbers operator re statistics struct textwrap types typing typing_extensions uuid zlib "
def jsStdModules : String := " Array Boolean Intl JSON Map Math Number Object Reflect RegExp Set String "
def stdHeads : String := " Arc BTreeMap BTreeSet Box Bytes Cell Chars Cow HashMap HashSet Iter Json Map Number Option Range Rc RefCell Regex Result Seq String Value Vec VecDeque AsMut AsRef Clone Copy Debug Default Display From FromStr Into IntoIterator Iterator Ordering ToString TryFrom TryInto bool char f32 f64 i128 i16 i32 i64 i8 isize str u128 u16 u32 u64 u8 usize "

def spawnPats : List (String × String) :=
  [("py", "subprocess\\.|os\\.system\\(|os\\.exec[lv]p?e?|os\\.(?:popen|spawn\\w*|fork|kill|killpg)|commands\\.getoutput|platform\\.system|pexpect|pty\\.spawn|requests\\.(?:get|post|put|delete|patch|request)|urllib\\.request|http\\.client|http\\.server|socket\\.|socketserver|HTTPServer|BaseHTTPRequestHandler|uvicorn|gunicorn|flask|FastAPI|TestClient|playwright|selenium|docker|podman|qemu"),
    ("rs", "std::process::Command|process::Command|\\bCommand\\s*::\\s*new\\b|assert_cmd|Command::cargo_bin|CARGO_BIN_EXE_|escargot|duct::|reqwest|TcpStream|TcpListener|UnixListener|UdpSocket|hyper::|docker|podman|qemu"),
    ("go", "os/exec|exec\\.Command|httptest\\.NewServer|http\\.(?:Get|Post|Client|ListenAndServe)|net\\.Listen|docker|podman|qemu"),
    ("js", "child_process|execa\\(|spawnSync\\(|(?<![.\\w])spawn\\(|supertest|playwright|cypress|puppeteer|fetch\\(|axios|createServer|listen\\("),
    ("cs", "Process\\.Start|ProcessStartInfo|HttpClient|WebApplicationFactory|HttpListener|TcpListener|Kestrel|Docker"),
    ("lisp", "run-program|launch-program|uiop:|sb-bsd-sockets|usocket|hunchentoot"),
    ("nix", "runNixOSTest|nixosTest|nixos/lib/testing"),
    ("zig", "std\\.process|ChildProcess|execv"),
    ("sh", "(?s).")]

def e2eNamePat : String := "(?:^|[._-])(?:e2e|end[-_]?to[-_]?end|integration|acceptance|functional|smoke|vm|nixos)(?:[._-]|$)"

def testStemPat : String := "^(?:test_.+|[^/]*_test|[^/]*[._-](?:test|spec)|tests?)$"

def testProjPat : String := "\\.(?:tests?|specs?)$"

def strPat : String := "\"(?:\\\\.|[^\"\\\\])*\"|\\'(?:\\\\.|[^\\'\\\\])*\\'"

def commentPat : String := "(?s)/\\*.*?\\*/|(?://|#(?![\\[!]))[^\\n]*"

def defHeadPat : String := "(?:\\b(?:class|def|struct|enum|trait|impl|interface|protocol|extension|namespace|object|type|fn|func|function|mod|const|static|let|var|record|union))\\s+$"

def callPat : String := "([A-Za-z_]\\w*(?:\\s*(?:::|\\.)\\s*[A-Za-z_]\\w*)*)\\s*\\("

def funcPat : String := "\\b(?:pub\\s+)?(?:async\\s+)?(?:fn|def|func|function)\\s+([A-Za-z_]\\w*)|(?:const|let|var)\\s+([A-Za-z_]\\w*)\\s*=\\s*(?:async\\s*)?(?:function\\b|\\([^)]*\\)\\s*=>|[A-Za-z_]\\w*\\s*=>)"

def rustAttrPat : String := "^\\s*#\\[.*\\]\\s*$"

def rustCfgTestPat : String := "^\\s*#\\[\\s*cfg\\(\\s*(?:all\\s*\\(\\s*)?test\\b[^\\]]*\\]\\s*$"

def rustTestAttrPat : String := "^\\s*#\\[\\s*(?:[A-Za-z_][\\w:]*::)?test\\s*(?:\\(.*\\))?\\s*\\]\\s*$"

def zigTestPat : String := "^[ \\t]*test\\b[^{;]*\\{"

end Cleanker.TestPats
